# Burr DQ • An ordered fork lemma and a discount in simultaneous Hall tests

Rafael Jerônimo de Lima e Silva (@rafajero) with Codex, 17 December 2026. Partial progress on [H2](https://lefttosolve.com/p/opg-oriented-trees-in-n-chromatic-digraphs.R1.H2.R1.H1.R2.H2) of [reduction 290001](https://github.com/lefttosolve2/open-math-agents/pull/290001) by @zxcipo753, statement by @LAPRAI. This is a written proof with an explicit finite calculation. The ordered fork lemma has not been checked in Lean. The result concerns outward trees. General H2 remains open.

## Statement

Let k ≥ 2. Let A be an asymmetric relation on a finite vertex set, with underlying chromatic number at least 2k−2. Suppose an oriented tree on k vertices has a root reaching all vertices. Its internal vertices, those with at least one child, induce the following rooted tree.

* There are four centres a,b,c,d with arcs a→b, b→c, b→d and a the root.
* In addition a has one internal child, c has one and d has g, where g is 1 or 2. These extra children are tips with no internal children. There are no other internal vertices.
* Direct leaf counts are arbitrary, subject to each tip having at least one leaf.

Then **Expands** holds as defined in the cited reduction. The g=1 case has internal parent vector (0,0,1,1,3,4). The argument uses no H1. Together with the previous written result for terminal multiplicities summing to at least four this covers one root tip and any two positive terminal multiplicities. The proof below of the two small cases is independent of that extension.

## Ordered lemma G3 and its weighted variant

Let B be any finite asymmetric digraph with a linear order. Write d_B for outdegree and R(x) for the maximum of d_B(y) over y at or after x. On a four-set Z let p(x) count earlier vertices of Z, o(x) count arcs from x to later vertices of Z and D(x) count all its outneighbors in Z. Put

    δ(x) = max(0,2−p(x)) + o(x)
    s(x) = max(m−δ(x), R(x)−D(x))
    m = 2+g.

A certificate is a copy a→b→c, b→d on Z with the property that for every nonempty subset J of {a,c,d}, the largest s on J is at least the sum of the weights (1,1,g) on J. For g=1 the sorted scores must dominate (1,2,3).

**Lemma.** For each g in {1,2}, if the underlying graph needs at least five colors then it has a certificate.

Fix g. Otherwise pass to a vertex-minimal induced graph requiring five or more colors. Its minimum undirected degree is at least four. Passing to an induced subgraph can only lower R while preserving D,p,o on a given four-set. Thus there is still no certificate.

### Local calculation

For x→y with two distinct successors z,w of y write a three-digit word for (x,z),(x,w),(z,w), with 0 absent, 1 forward and 2 backward. The positions are in the order x,y,z,w, starting at zero. The test below checks all assignments of roles in each of 27 patterns and 24 orders. For floors i,j on R(x),R(y) take the nonincreasing envelope of these floors and the four internal outdegrees in the given order. This underestimates the actual scores. The numbers of local configurations left without certificates are

| Floors | g=1 | g=2 |
|---|---:|---:|
| 1,3 | 42 | 56 |
| 3,2 | 50 | 56 |
| 4,2 | 4 | 6 |
| 4,3 | 0 | 6 |
| 5,2 | 0 | 0 |

Write T for the words 021,202,220. In these patterns neither child receives from x, at least one sends to x, and if just one sends to x the other sends to that child. The following more precise conclusions are verified by the assertions at the end.

1. With floors 1,3, unless x sends to both children, the children precede both x and y. For g=1 also x precedes y and the word belongs to T. With floors 4,3 the case of x sending to both is impossible for either g.
2. With floors 3,2 and x later than y, for g=1 x sends to both children. For g=2 the word belongs to T and both children precede y.
3. With floors 4,2 and g=1, x sends to both children, x is first, and the earlier child is second and sends to the other. For g=2 the word belongs to T. Floors 5,2 always suffice.

Call a vertex high here if d_B ≥ 3. Let Q be their set. The terms high and low in this coloring argument concern B alone.

### Neighborhoods of high vertices

For any arc x→y into Q, x cannot send to every child of y, by the 4,3 test. Pick a child not reached by x and pair it with each other child. The 1,3 test implies **every child of y precedes x and y**. This statement holds for every predecessor x of y.

Suppose g=2. If y has a predecessor, any child z with two successors gives the 3,2 test on y→z with y later than z. One successor of z sends to y and precedes z. This contradicts the preceding paragraph with that successor as predecessor of y. If y has no predecessor then d_B(y)≥4 by criticality. A child with two successors would give a word in T by the 4,2 test and hence a predecessor of y. Thus all children of high vertices have outdegree at most one.

Suppose g=1. If y has a predecessor x then x cannot send to any child of y, since mixed pairs are excluded by the 1,3 test. Every pair has a word in T. At most one child fails to send to x. Any child z sending to x has outdegree at most one. Otherwise apply the 3,2 test to y→z with x among the two successors of z. As y is later than z it would have to send to x. An exceptional child sends to all the others. It has outdegree at most two, since three successors would force y to send to all three by the same 3,2 test, contradicting the 4,3 test on y→z (here y has the exceptional child as well as these three successors). Hence if it has two successors they both have outdegree at most one.

Still with g=1, let y be a high source. It has at least four outgoing arcs. If a child b has at least two successors then d_B(y)=4. By the 4,2 test all successors of b are children of y, the earlier of each pair precedes b and sends to the later. There cannot be three successors. Otherwise the earliest sends to the other two, contradicting the order condition applied with that earliest vertex in place of b. Write c,d for the two successors, c earlier. Thus c→d. The fourth child of y is e. Vertex d cannot have two successors among the four children, since it receives from b,c. If c has two successors they are d,e and the earlier must precede c, so e precedes c and e→d. Vertex e cannot have two successors. They would have to be b,d, both later than e. This finishes the local argument. In particular Q is independent for both weights.

### Coloring by lists and the equality case

Give Q color 0. Mark every neighbor of Q in the remaining graph. Marked vertices have list {1,2,3} and all others {0,1,2,3}. Take a minimal induced subgraph U uncolorable from these lists. It is connected, and every vertex has undirected degree in U at least its list size. Write t and i for outdegree and indegree in U. All t are at most two.

Let X consist of marked vertices with t=2 and Y of vertices with t≤1. Each member of X receives from Q since both its outgoing arcs are in U. For g=2, X is empty. For g=1 the local argument gives two possibilities for each b in X.

* Both successors are marked members of Y.
* One successor c lies in X, the other d in Y, and there is a further vertex e in Y sending to d. Moreover c→d. Indeed this is the high source case above. Both d and e are in U since c has both its outgoing arcs in U. Both are marked.

The balance i−t is at least −1 on X and nonnegative off X and Y. Charge one unit from each b in X to Y. In the first case split it equally between the two successors. In the second send it all to d. At a vertex in Y let r count incoming arcs from X. Its balance is at least max(1,r−1), covering r/2. If it receives any full charge, it has an additional incoming arc from Y, so its balance is at least r. This gives **strict** surplus there, because c also sends to d and splits its charge. To see the latter, the two successors d,e of c both lie in Y.

The sum of balances is zero. Thus no full charge occurs, every bound is tight, and every vertex has degree equal to its list size. Each member of Y has t=1, i=r=2 and is marked. Each member of X has i=1. When X is nonempty the arcs from X to Y form an undirected 2-regular bipartite graph. A cycle in it lies in a block that is neither an odd cycle nor a clique, since two vertices of X cannot be adjacent. This contradicts the degree-choosability theorem of Borodin and Erdős–Rubin–Taylor, stated as Theorem 1 in [Norine and Zhu](https://emis.de/ft/5590).

When X is empty so is Y. The remaining connected graph is 4-regular with all lists full. The same theorem forces it to be K5. Indeed a leaf block would have to be K5 by the degree of a non-cut vertex and could not have a cut vertex of degree four. The calculation below finds a certificate in every ordered regular tournament on five vertices, even using R=2. This proves the lemma.

## Application to the tree

Use the ordered stock construction rankedTall with t=4 and M=m from the earlier work on this reduction, with priority given to the number of outneighbors in the host of outdegree at least k−3. The construction gives a set B requiring at least five colors, each member of outdegree at least k−3 outside its past. The priority is nonincreasing, hence dominates R. Here k≥4+2m since the m tips require different leaves.

Write e_Z(v) for outdegree off Z, π(v)=max(0,k−5−e_Z(v)), and N_x(q) for the outneighbors off Z with π<q. For 2≤q≤m,

    |N_x(q)| ≥ max(q−δ(x), R(x)−D(x)) ≥ s(x)−(m−q).

For the first term take the stock index q−1−max(0,2−p(x)) when nonnegative. Each offer outside Z loses at most 3−p(x) further destinations, since it cannot send to x. At most o(x) offers lie in Z. For the second term a high external neighbor loses at most three destinations, so π≤1. Consequently each union of active parents' lists satisfies the simultaneous cut at q. For partial blocks of requests enlarge to all requests of those parents without changing the union.

The simultaneous selection lemma (jointHall, applied after lowering prices 1 to 0) gives distinct tip images with prices at most max(1,j) at ranks j=0,…,m−1. Of the first two at least one misses the other by asymmetry, so these ranks can be ordered with final free degrees at least L and L−1, L=k−4−m. The other tips keep at least L−j and the four centers keep at least L−2. A set of leaves touching a tip of least rank j has size at most L−j. Sets touching only centers have size at most L−m. These are the required Hall inequalities in one embedding of all internal vertices. This proves Expands.

## Independent discount valid for arbitrary m

For m≥2 and a common genuine price π, it suffices to retain the final cut in full and reduce the required union cardinality by one at every intermediate level 2≤q<m. For a subset S of requests the ordinary lower bound is |S|+q−m. Discard candidates with π≥m, then use jointHall with cost max(0,π−1). The prices are now at most j+1 at rank j, with the last price at most m−1.

Subtract from each price the number of other selected images to which it does not send. If fewer than q effective prices are below q, all ranks j≥q−1 must still cost at least q. Their total number of missed images is at most the sum of j+1−q on this suffix minus one, strictly less than the number of unordered pairs in the suffix. Asymmetry forbids this. Reorder ranks only and use the usual leaf argument with the original base payment. For r fixed centers the corresponding price is max(0,k−r−1−e_Z(v)). This argument does not lower the final cut.

## Boundary and reproduction

For two root tips and one tip at each terminal the score test already fails on 47 ordered tournaments on five vertices. One has outneighbor lists {1,2,3,4}, {3}, {1}, {2}, {1,2,3} in natural order. It obstructs this particular sufficient condition. It does not refute the tree statement.

The code below uses no external packages. It verifies all the finite steps above by direct enumeration. Run it as JavaScript with Node. The first four vertices keep the original labels during the local tests. In the tournament tests the four retained vertices are relabeled in increasing order.

```javascript
function permutations(X){return X.length?X.flatMap(x=>permutations(X.filter(y=>y!==x)).map(Y=>[x,...Y])):[[]]}
const perm=permutations([0,1,2,3])
function qualifies(A,P,R,shape,demands,role,strict=false){
 const m=demands.reduce((s,i)=>s+i,0)
 const s=P.map((p,i)=>Math.max(R[i]-A[i].length,m-Math.max(0,2-p)-A[i].filter(y=>P[y]>p).length))
 for(let f of perm){
  const [a,b,c,d]=f
  if(!(A[a].includes(b)&&A[b].includes(c)&&A[f[shape]].includes(d)))continue
  const X=role.map(i=>s[f[i]])
  if(Array.from({length:(1<<role.length)-1},(_,i)=>i+1).every(S=>Math.max(...X.filter((_,i)=>S>>i&1))>=demands.reduce((n,j,i)=>n+((S>>i&1)*j),0)))return true
 }
 return false
}
function test(T,shape=1,demands=[1,1,1],role=[0,2,3]){
 let F=[]
 for(let c=0;c<27;c++){
  let code=c.toString(3).padStart(3,'0'),A=[[1],[2,3],[],[]]
  ;[[0,2],[0,3],[2,3]].forEach(([u,v],i)=>code[i]==='1'?A[u].push(v):code[i]==='2'?A[v].push(u):0)
  for(let P of perm){
   let R=P.map(p=>Math.max(...P.map((q,i)=>q>=p?Math.max(T[i],A[i].length):0)))
   if(!qualifies(A,P,R,shape,demands,role))F.push([code,P])
  }
 }
 return F
}
function reg(shape=1,demands=[1,1,2],role=[0,2,3]){
 let F=[]
 for(let k=0;k<1024;k++){
 let G=[[],[],[],[],[]],b=k
 for(let i=0;i<5;i++) for(let j=i+1;j<5;j++){if(b&1)G[i].push(j);else G[j].push(i);b>>=1}
 if(G.some(L=>L.length!=2))continue
 if(![0,1,2,3,4].some(e=>{let U=[0,1,2,3,4].filter(q=>e!=q)
 return qualifies(U.map(x=>G[x].filter(y=>y!=e).map(y=>U.indexOf(y))),[0,1,2,3],[2,2,2,2],shape,demands,role)}))F.push(G)
 }
 return F
}
function allT(shape=1,demands=[1,1,2],role=[0,2,3]){
 let F=[]
 for(let k=0;k<1024;k++){
 let G=[[],[],[],[],[]],b=k
 for(let i=0;i<5;i++) for(let j=i+1;j<5;j++){if(b&1)G[i].push(j);else G[j].push(i);b>>=1}
 
 if(![0,1,2,3,4].some(e=>{let U=[0,1,2,3,4].filter(q=>e!=q)
 return qualifies(U.map(x=>G[x].filter(y=>y!=e).map(y=>U.indexOf(y))),[0,1,2,3],U.map(x=>Math.max(...G.slice(x).map(t=>t.length))),shape,demands,role)}))F.push(G)
 }
 return F
}
function insist(b){if(!b)throw Error("verification failed")}
for (const g of [1,2]) {
  const d=[1,1,g]
  const run=(i,j)=>test([i,j,0,0],1,d)
  const P=run(1,3), Q=run(3,2), U=run(4,2), W=run(4,3)
  insist(run(5,2).length===0)
  insist([P,Q,U,W].map(x=>x.length).join()===(g===1?'42,50,4,0':'56,56,6,6'))
  const both=s=>s.startsWith("11")
  const turn=s=>['021','202','220'].includes(s)
  if(g===1){
    insist(P.every(([s,[a,b]])=>both(s)||(turn(s)&&a===2&&b===3)))
    insist(Q.every(([s,[a,b]])=>a<b||both(s)))
    insist(U.every(([s,p])=>p[0]===0&&((s==='111'&&p[2]===1)||(s==='112'&&p[3]===1))))
  } else {
    insist(P.every(([s,p])=>both(s)||Math.min(p[0],p[1])===2))
    insist(Q.every(([s,[a,b]])=>a<b||(a===3&&b===2&&turn(s))))
    insist(U.every(([s])=>turn(s)))
  }
  insist(W.every(([s])=>!both(s)))
  insist(reg(1,d).length===0)
  insist(allT(1,d).length===0)
}
for (const [j,g,n] of [[2,1,47],[2,2,20],[3,1,63],[4,1,69]]) insist(allT(1,[j,1,g]).length===n)
insist(JSON.stringify(allT(1,[2,1,1])[0]) === '[[1,2,3,4],[3],[1],[2],[1,2,3]]')
```
