// node Verify81.js   (ES2022, no dependencies)
// E628-414. Critical crossing inside the canonical two remaining classes.
// Verifies witnesses. The universal implication uses the Mycielski
// argument in the accompanying P81 note, not exhaustive enumeration of 5-colourings.
'use strict'
function check(b){ if(!b) throw Error('check failed') }
function cycle(n){return Array.from({length:n},(_,i)=>[i,(i+1)%n])}
function my(n,E){return [...E,...E.flatMap(([i,j])=>[[i,n+j],[j,n+i]]),...Array.from({length:n},(_,i)=>[2*n,n+i])]}
const range=n=>Array.from({length:n},(_,i)=>i)
const A=range(9), B=range(19).map(i=>9+i)
const X=[0,3,6,9,12,15], h=28, S=[...X,h], Y=36,Z=37
const E=[...cycle(9),...my(9,cycle(9)).map(([a,b])=>[a+9,b+9]),...A.flatMap(a=>B.map(b=>[a,b]))]
const pins=[4,2,1,3,0,5,5]
const rows=[[0,3],[1,3],[2,3],[1,4],[2,4],[0,5]]
const supports=['012','014','024','134','234','0123']
const cols=range(7).map(i=>29+i)
for(const i of X) E.push([h,i])
for(const j of range(7))for(const i of range(6))
  if(i!==pins[j] && !(j===4 && i===5))E.push([cols[j],X[i]])
E.push([Y,Z],[Y,X[1]],[Y,X[4]],[Z,X[2]],[Z,X[3]])
const adj=(a,b)=>E.some(([i,j])=>a===i&&b===j||a===j&&b===i)
const allDiff=t=>new Set(t).size===t.length
// Equality gadget: remove the edge from the apex to the copy of the previous apex.
let L=[[0,1]],n=2,col=[0,1]
for(let i=2;i<5;i++){L=my(n,L);n=2*n+1;col=[...col,...col,i]}
const gadget=my(n,L).filter(([i,j])=>i!==2*n||j!==2*n-1)
const witness=[...col,...col,4]
check(gadget.every(([i,j])=>witness[i]!==witness[j]))
const links=[]
for(const i of S)for(const j of S)if(i<j&&!adj(i,j))links.push([i,j,true])
cols.forEach((v,j)=>links.push([v,X[pins[j]],false]))
let N=38,full=E.slice()
for(const [a,b,diff] of links){
 const t=range(2*n-1).map(()=>N++)
 t.push(a,diff?N++:b)
 for(const [i,j] of gadget)full.push([t[i],t[j]])
 if(diff)full.push([t[2*n],b])
}
const ng=range(N).map(()=>new Set())
for(const [i,j] of full){check(i!==j);ng[i].add(j);ng[j].add(i)}
function clique(P,k){if(!k)return true
 for(const i of P)if(clique(P.filter(j=>j>i&&ng[i].has(j)),k-1))return true
 return false}
check(clique(range(N),4)&&!clique(range(N),5))
const K=[X[1],X[3],X[2],X[4],Y,Z,30,29]
function can(V,k){
 const c={}
 function go(i){
  if(i===V.length)return true
  const v=V[i]
  for(let a=0;a<k;a++)if(!V.slice(0,i).some(w=>ng[v].has(w)&&c[w]===a)){
   c[v]=a;if(go(i+1))return true
  }return false
 }return go(0)
}
check(!can(K,3)&&K.every(i=>can(K.filter(j=>j!==i),3)))
check(can(K.slice(2),2)&&[0,1].every(i=>can([K[i],...K.slice(4)],2)))
const baseB=[null,0,1,0,1,0,1,0,1,2,0,2,0,2,0,2,0,2,1]
let cases=0
for(const [r,[a,b]] of rows.entries()){
 const f=Array(N).fill(null)
 for(let i=1;i<9;i++)f[(3*a+i)%9]=i%2
 for(let i=1;i<19;i++)f[9+(i===18?18:(i%9+3*(b-3))%9+9*Math.floor(i/9))]=2+baseB[i]
 f[h]=4
 cols.forEach((v,j)=>f[v]=f[X[pins[j]]]??4)
 f[Y]=f[X[2]]??4;f[Z]=f[X[4]]??4
 if(f[Y]===f[Z]||[X[3],X[2]].some(v=>f[v]===f[Z])) f[Z]=range(5).find(c=>![Y,X[3],X[2]].some(v=>f[v]===c))
 const terminals=S.filter(v=>f[v]!=null)
 check(allDiff(terminals.map(v=>f[v]))&&terminals.length===5)
 const U=cols.filter(v=>adj(v,X[a])&&adj(v,X[b]))
 check(U.join()===[...supports[r]].map(i=>29+Number(i)).concat(r<5?[34,35]:[]).join())
 for(const pick of r<5?[34,35]:[null]){
  const T=[h,...U.filter(v=>v<34||v===pick)]
  check(T.length===5&&allDiff(T.map(v=>f[v]))&&T.every(i=>T.every(j=>!adj(i,j))))
  cases++
 }
 if(r===1)check(K.slice(2).every(v=>[f[X[2]],f[X[4]]].includes(f[v])))
 let off=38
 for(const [i,j,diff] of links){
  const color=f[i]??(diff?((f[j]+1)%5):(f[j]??0))
  if(f[i]!=null&&f[j]!=null)check((f[i]!==f[j])===diff)
  for(const c of witness.slice(0,2*n-1))f[off++]=(color+c+1)%5
  if(diff)f[off++]=color
 }
 check(off===N&&f.filter(c=>c==null).length===2)
 check(full.every(([i,j])=>f[i]==null||f[j]==null||f[i]!==f[j]))
}
console.log(JSON.stringify({N,edges:full.length,links:links.length,rows:rows.length,cases}))
