# Burr L13 · A single mixed hub of eccentricity at most two

**Partial result at the original threshold.** [Thirteen.radiusTwo](MixedBound.lean) proves containment in every finite digraph whose underlying graph has chromatic number at least 2k−2. In this family the unique mixed vertex x has both a predecessor and a successor, and every vertex is at undirected distance at most two from x. Every other vertex is a source or a sink. The eccentricity condition is on x itself. There is no girth or semidegree assumption on the host.

## The exact family

| Role | Arcs | Count |
|---|---|---|
| Incoming active neighbours | P → x | r |
| Outgoing active neighbours | x → Q | s |
| Private leaves of P | P → leaf | a |
| Private leaves of Q | leaf → Q | b |
| Direct leaves | leaf → x and x → leaf | i and j |

Write R=r+i, S=s+j and k=1+R+S+a+b. We require R,S>0. Each active neighbour has at least one private leaf. Either active set may be empty, including both at once. No restriction on the distribution of the leaves or on the imbalance is needed.

The formal theorem takes a relabelling of Fin k by the disjoint sum Tree and two surjections specifying the private leaves. The relabelling must send each target arc to Edge. For a tree as described, root it at x, separate the children according to direction and whether they have descendants, and enumerate the two sets of grandchildren according to their parent side. The tree property gives a unique parent, and the source or sink condition forces the directions. This supplies the data informally. The Lean theorem starts with those data.

## Proof

Apply [pruneHost and core](UnionCore.lean) to get an orientation with the same underlying graph and a set Z which is not (2m+1)-colourable, where m=k−2. The induced minimum degree is at least 2m+1. Let X contain the vertices of Z with host outdegree at least m+1. Every vertex of Y=Z∖X has indegree at least m+1.

Write H for the vertices in X with fewer than R predecessors in X, and K for those in Y with fewer than S successors in Y. Put d=b+R and e=a+S. [Thirteen.pool](MixedSelect.lean) chooses an inclusion-maximal G **disjoint from H** such that each nonempty U⊆G with |U|≤s has some vertex with more than d predecessors outside U. The forbidden set only restricts membership. Neighbourhoods are measured in the whole host. If z lies outside G and H, inserting z fails on a set containing z. This bounds its outside-G indegree by d and its full indegree by d+s−1. In particular Y⊆G, since d+s≤m+1. Form F dually with K,e,r, obtaining X⊆F.

[chooseSide](MixedSide.lean) and [findSetup](MixedHall.lean) give one of the following.

* Some x∈X has R predecessors in X and at least s successors in G.
* Some x∈Y has S successors in Y and at least r predecessors in F.

Here is the colouring contradiction if both fail. Up to reversal assume e+r+S≤m+1. This is S≤b+i. The reverse condition is R≤a+j. Both cannot fail since a≥r and b≥s.

1. Precolour L=K∪M∪N with M=(Y∖K)∩F and N=(X∖H)∩G. K has maximum internal outdegree below S, M has indegree from F below r and N has outdegree into G below s. The degree-sum bound in every induced subgraph gives at most 2S−1 colours on K and at most 2(r+s)+1 for M∪N. Empty classes are allowed.
2. Extend to X. On H pay twice the indegree from X plus all colours used on L. This costs at most 2(R−1)+2(S+r+s)≤2m. Every remaining uncoloured X vertex outside H pays twice its indegree outside G plus all its neighbours in G. This is at most d+(d+s−1)+(s−1)≤2m whenever this case occurs. The exclusion of H from G is crucial. It puts every uncoloured X vertex outside G, so internal arcs get paid at the head. Also L⊆G.
3. Extend to the remaining Y vertices. They lie outside F and K. Dually they pay twice their outdegree outside F, all neighbours in F, and at most 2S−1 colours on K. This costs at most e+(e+r−1)+(r−1)+(2S−1)≤2m. All precoloured vertices are in F or K. The extension preserves the colours on K.

[biPaint](MixedPaint.lean) makes the accounting precise by list colouring. For any nonempty subset of uncoloured vertices the summed internal degrees plus forbidden colour counts are at most 2m times its size. Some vertex therefore has internal degree smaller than its list. Remove it, colour recursively, and reinsert. This contradicts the choice of Z.

In the first outcome choose R incoming vertices and s outgoing parents. For any nonempty set of private requests on the outgoing parents, let U be the touched parents. There are at most b−s+|U| requests by surjectivity. A witness in U has at least b+R+1 predecessors outside U. Deleting the centre, the R incoming vertices and the s−|U| other parents leaves at least b−s+|U| places. Hall gives distinct images. Each remaining request on P or x has a parent with outdegree at least k−1 and no loop. Even after deleting all occupied vertices it has at least as many choices as the total number of remaining requests. Apply Hall again. [realize and turn](MixedBound.lean) perform the assembly and reversal.

## Why the same centre can fail at depth three

[MixedBlock.lean](MixedBlock.lean) checks a 23-vertex orientation of the Mycielski graph of K₁₁. Its chromatic number is exactly 12. The target has seven vertices and arcs p→x, x→q, p→u, v→q, v→y, v→z. It has just one mixed vertex x.

The apex 22, p=17 and q=13 pass the local tests even using m=5. Taking u=3 and v=0 gives the first two layers. But for every successor q of 22, each predecessor v other than 22 has at most one other successor. Hence **no choice of the other vertices can complete this tree at 22**. At x=5 the full copy is (x,p,q,u,v,y,z)=(5,17,4,1,13,3,6). This disproves the fixed-centre extension rule. Burr holds in the example.

[viaRemaining](MixedRemaining.lean) reduces the exact original target to mixed trees outside Hub, using [the antidirected case](BurrAntidirected.lean). The next test is to require a predecessor of q with enough additional successors before accepting a centre, and control the chromatic cost of rejecting the other centres. Multiple mixed vertices also remain open.

## Checks and provenance

Lean 4.33.1, reduced local imports, 30 declarations audited including reused list-colouring helpers. Only propext, Classical.choice and Quot.sound occur. Start with the previously built [FillOne](FillOne.lean) and [UnionCore](UnionCore.lean) modules. Compile MixedPaint, MixedSelect, MixedSide, MixedHall and MixedBound in that order. For the reduction and example, build BurrAntidirected as in [UnionNotes](UnionNotes.md) and then MixedRemaining and MixedBlock. The restricted pool proof adapts [Reservoir](Reservoir.lean). The density reduction from L12 is separate from the new containment proof.

Run `python3 verify_mixed.py` for 1,632 independent test records. These include all 64 labelled tournaments on four vertices for the smallest mixed star, 256 deterministic tournaments per shape for six other shapes, and 32 instances of the obstruction with two through 33 extra children. The larger tournaments are samples. The separate Lean proof establishes the universal family theorem and the seven-vertex example.
