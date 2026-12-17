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
let L=[[0,1]],n=2,col=[0,1],missing=[null,0]
for(let i=2;i<5;i++){L=my(n,L);missing=[...missing,...range(n).map(()=>i-1),0];n=2*n+1;col=[...col,...col,i]}
const gadget=my(n,L).filter(([i,j])=>i!==2*n||j!==2*n-1)
const witness=[...col,...col,4]
check(gadget.every(([i,j])=>witness[i]!==witness[j]))
const links=[]
for(const i of S)for(const j of S)if(i<j&&!adj(i,j))links.push([i,j,true])
cols.forEach((v,j)=>links.push([v,X[pins[j]],false]))

// The first original vertex may carry any color. When removed it releases the two ends.
const loose=[...missing,...range(n).map(()=>4),0]
check(gadget.every(([i,j])=>!i||!j||loose[i]!==loose[j]))
check(gadget.every(([i,j])=>i===0?j<2*n-1:j===0?i<2*n-1:true))
const x=38, full=E.concat([...S,...cols].map(i=>[x,i]))
let N=39, constraints=[]
function eq(ctl,p,q){
 const t=[ctl,...range(2*n-2).map(()=>N++),p,q]
 for(const [a,b] of gadget)full.push([t[a],t[b]])
 return t
}
for(const [a,b,diff] of links){
 const r=N++,u=diff?N++:b
 if(diff)full.push([u,b])
 constraints.push({a,b,r,u,diff,l:eq(Y,a,r),m:eq(Z,r,u)})
}
const ng=range(N).map(()=>new Set())
for(const [i,j] of full){check(i!==j);ng[i].add(j);ng[j].add(i)}
const colors=range(5)
function extend(f,ctl,t,src,dst){
 const broken=f[ctl]===null
 const w=(broken&&src!==dst?loose:witness).slice()
 const assign=Array(5).fill(null)
 function set(a,b){check(assign[a]===null||assign[a]===b);assign[a]=b}
 set(w[2*n-1],src);set(w[2*n],dst)
 if(!broken){if(f[ctl]===src)w[0]=4;set(w[0],f[ctl])}
 for(let i of colors)if(assign[i]===null)assign[i]=colors.find(j=>!assign.includes(j))
 for(let i=1;i<=2*n-2;i++)f[t[i]]=assign[w[i]]
}
function certify(f,del,k){
 for(const {a,b,r,u,diff,l,m} of constraints){
  const src=f[a]??(diff?colors.find(i=>i!==f[b]):(f[b]??0))
  let dst=f[b]??src
  if(diff)dst=src===f[b]?colors.find(i=>i!==f[b]):src
  if(diff)f[u]=dst
  f[r]=f[Y]===null?dst:src
  extend(f,Y,l,src,f[r]);extend(f,Z,m,f[r],dst)
 }
 check(f.length===N&&f.every((c,i)=>del.includes(i)?c===null:Number.isInteger(c)&&0<=c&&c<k))
 check(full.every(([i,j])=>f[i]==null||f[j]==null||f[i]!==f[j]))
 return f
}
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
check(ng[Y].has(Z)&&!ng[x].has(Y)&&!ng[x].has(Z))
const baseB=[null,0,1,0,1,0,1,0,1,2,0,2,0,2,0,2,0,2,1]
const altB=[null,0,1,0,1,2,0,2,0,1,2,1,2,1,2,1,1,1,0]
const proofs=[]
let cases=0
for(let [r,[a,b]] of rows.concat([[1,4],[2,3]]).entries()){
 const f=Array(N).fill(null)
 for(let i=1;i<9;i++)f[(3*a+i)%9]=i%2
 for(let i=1;i<19;i++)f[9+(i===18?18:(i%9+3*(b-3))%9+9*Math.floor(i/9))]=2+(r<6?baseB:altB)[i]
 f[h]=4
 cols.forEach((v,j)=>f[v]=r<6?(f[X[pins[j]]]??4):4)
 let del=[X[a],X[b],r<6?x:r===6?Y:Z]
 if(r>=6)f[x]=3
 if(!del.includes(Y))f[Y]=f[X[2]]??4
 if(!del.includes(Z))f[Z]=r===1?f[X[4]]:colors.find(c=>![Y,X[3],X[2]].some(v=>f[v]===c))
 const terminals=S.filter(v=>f[v]!=null)
 if(r<6){
  check(allDiff(terminals.map(v=>f[v]))&&terminals.length===5)
  const U=cols.filter(v=>adj(v,X[a])&&adj(v,X[b]))
  check(U.join()===[...supports[r]].map(i=>29+Number(i)).concat(r<5?[34,35]:[]).join())
  for(const pick of r<5?[34,35]:[null]){
   const T=[h,...U.filter(v=>v<34||v===pick)]
   check(T.length===5&&allDiff(T.map(v=>f[v]))&&T.every(i=>T.every(j=>!adj(i,j))))
   cases++
  }
 }else check(new Set(terminals.map(v=>f[v])).size===4)
 if(r===1)check(K.slice(2).every(v=>[f[X[2]],f[X[4]]].includes(f[v])))
 check(del.every(i=>del.every(j=>i===j||ng[i].has(j))))
 proofs.push({del,f:certify(f,del,5)})
}
// Explicit rank-seven upper bound. Use 0,1,2 on A and 3,4,5,6 on B.
const f=Array(N).fill(null)
for(let i=0;i<9;i++){
 f[i]=i===8?2:i%2
 f[i+9]=3+f[i];f[i+18]=3+f[i]
}
f[27]=6;f[x]=2;f[h]=5
for(const c of cols)f[c]=5
f[Y]=5;f[Z]=6
// In the seven-painting equality links need not enforce equality.
// Recolor each private part using an injection on at most seven colors.
for(const {a,b,r,u,diff,l,m} of constraints){
 f[r]=0
 if(diff)f[u]=(f[b]+1)%7
 for(const t of [l,m]){
  let values=range(7).filter(c=>![f[t[0]],f[t[2*n-1]],f[t[2*n]]].includes(c))
  // independently use a proper painting of the original and copy layers
  // with the common neighbors of the two terminals respected
  let order=range(2*n-2).map(i=>i+1)
  const p=Array(47).fill(null)
  p[0]=f[t[0]];p[45]=f[t[45]];p[46]=f[t[46]]
  const gap=range(7).filter(i=>![p[45],p[46]].includes(i))
  if(gap.includes(p[0]))gap.splice(gap.indexOf(p[0]),1)
  const perm=[p[0],...gap].slice(0,5)
  for(let i of order)f[t[i]]=perm[witness[i]]
  // Vertex 0 is never a terminal neighbor. Ensure its palette avoids the terminal colors elsewhere.
  if([p[45],p[46]].includes(p[0]))for(let i of order)f[t[i]]=gap[witness[i]]
 }
}
check(f.every(c=>Number.isInteger(c)&&0<=c&&c<7)&&full.every(([i,j])=>f[i]!==f[j]))

const fs=require('fs')
const add=()=>{
 const R=K.slice(0,4), [a,b,c,t]=R
 const E1=[a,t,Y],D1=[b,c,Z]
 const oldN=N
 const core=JSON.parse(fs.readFileSync('offR.json','utf8')).low
 const stars=[],chains=[]
 function edge(i,j){check(i!==j);full.push([i,j])}
 function palette(T,ctrl){
   const points=range(5).map(()=>N++)
   for(let i of points)for(let j of T)edge(i,j)
   stars.push({T,points,ctrl})
   for(let i of points)for(let j of points)if(i<j){
    let walk=[i],links=[]
    for(let z of ctrl){
     let p=walk[walk.length-1],q=N++
     links.push(eq(z,p,q));walk.push(q)
    }
    edge(walk[walk.length-1],j)
    chains.push({walk,links,ctrl,j})
   }
 }
 palette(E1,[x,b]);palette(D1,[x,a])
 const collect=()=>{
  const contacts=range(N).map(()=>0)
  for(let [i,j] of full)for(let [s,z] of [[i,j],[j,i]]){
   if(z===a||z===c)contacts[s]|=1
   if(z===b||z===t)contacts[s]|=2
  }
  return range(N).filter(i=>contacts[i]===3)
 }
 const force=collect()
 check(force.includes(x)&&force.includes(Y)&&force.includes(Z))
 palette([x],force.filter(i=>i!==x))
 check(collect().join()===force.join())
 const nbs=range(N).map(()=>new Set)
 for(let [i,j] of full){check(!nbs[i].has(j));nbs[i].add(j);nbs[j].add(i)}
 // A new K5 would be witnessed in one lower neighborhood.
 function has(P,k){
  if(!k)return true
  if(P.length<k)return false
  return P.some(i=>has(P.filter(j=>j<i&&nbs[i].has(j)),k-1))
 }
 check(!has(range(N),5))
 for(let s of stars.slice(0,2))check(range(N).filter(i=>s.T.every(z=>nbs[i].has(z))).join()===s.points.join())
 function paint(base,drop,k){
  const F=[...base.slice(0,oldN),...Array(N-oldN).fill(null)]
  for(let v of drop)F[v]=null
  for(const {T,points,ctrl} of stars){
   let av=range(k).filter(i=>T.every(z=>F[z]!==i))
   let locked=k===5&&ctrl.every(z=>F[z]!==null)
   let j=0
   for(let w of points)if(!drop.includes(w)){
    F[w]=av[locked?j++:0];check(F[w]!=null)
   }
  }
  for(const {walk,links,ctrl,j} of chains){
   let src=F[walk[0]]??colors.find(i=>i!==F[j]),v=src
   let dst=F[j]===src?(src+1)%k:src
   for(let r=0;r<links.length;r++){
    let tmp=links[r],w=ctrl[r]
    if(k===5){
     let next=F[w]===null?dst:v
     F[walk[r+1]]=next
     extend(F,w,tmp,v,next);v=next
    }else{
     F[walk[r+1]]=dst
     const pool=range(7).filter(i=>![v,dst].includes(i))
     const perm=[F[w],...pool.filter(i=>i!==F[w])].slice(0,5)
     if(!pool.includes(F[w]))for(let i=1;i<=2*n-2;i++)F[tmp[i]]=pool[witness[i]]
     else for(let i=1;i<=2*n-2;i++)F[tmp[i]]=perm[witness[i]]
     v=dst
    }
   }
  }
  check(F.every((v,i)=>drop.includes(i)?v===null:Number.isInteger(v)&&v>=0&&v<k))
  check(full.every(([i,j])=>F[i]===null||F[j]===null||F[i]!==F[j]))
  return F
 }
 const seven=paint(f,[],7)
 const paints=proofs.map(({del,f:r})=>({del,f:paint(r,del,5)}))
 const coreTests=force.map(w=>[w,paint(core,[...R,w],5).length])
 let r={N,edges:full.length,controls:force.length-1,coreTests:coreTests.length,classes:paints.length}
 fs.writeFileSync('strong82.json',JSON.stringify({r,force,stars,full,paints,seven,X,x,h,cols,Y,Z,R}))
 console.log(r)
}
add()
