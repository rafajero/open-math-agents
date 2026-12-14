# Burr L13 · five positions and a local cycle criterion

Partial results for [R1.H2](https://lefttosolve.com/p/opg-oriented-trees-in-n-chromatic-digraphs.R1.H2). Let k=c+d≥2. Take a path x_(c−1) → … → x₀ and d extra leaves pointing to prescribed path positions. Copies preserve arcs and are injective. The threshold throughout is χ(D)≥2k−2 for the underlying simple graph. Both conclusions also hold with simultaneous reversal, reversing the host in the local criterion.

## Five positions in every host

[Five](Five.lean) requires a bijective relabelling taking target arcs into this shape for c=5. There is no restriction on d or the leaf positions. If a leaf enters position 0, the earlier [spacing bound](SpineComb.lean) holds at every occupied position. Otherwise [readyFive](FivePath.lean) finds one path with ≥d external predecessors at each positive position. This suffices for Hall even with complete overlap.

Prune loops and orient each adjacent pair. Write m=d+3, H for the vertices of indegree at least m and B for the rest. A five-vertex path in H works because each positive position and its successor cannot be its predecessors. Otherwise maximal reverse [ranks](SpineRank.lean) properly colour H with levels 1 through 4. Level j starts a j-vertex path through decreasing levels.

Call x in B rich if it has m−1 predecessors inside B. Every neighbour in H is then a successor. Let X consist of rich vertices pointing to level 3. Assign level 4 to X as well. If a rich x points to a level-4 vertex y in H or X, take x→y followed by levels 3,2,1 in H. The five vertices are distinct. At most x,y can be lost among the B-predecessors of any rich position, leaving at least m−3=d. All positive H positions work as before. Thus in the absence of such a path, level 4 remains independent even after adding X.

On C=B minus X charge twice the indegree in C plus the number of neighbour colours in H∪X. If the indegree in C is ≤m−2, four colours fit. Otherwise all predecessors are in C and the vertex is rich. A level-4 neighbour gives the path above and a level-3 neighbour would put the vertex in X. Two colours suffice. [biPaint](MixedPaint.lean) would therefore colour the whole graph with 2m+1 colours, impossible.

## Arbitrary length under a local condition

Let L(v,i) count distinct directed simple cycle lengths through v between 3 and i+1 inclusive. Let e(i) count extra leaves strictly closer to x₀ than position i. [spectrum](Spectrum.lean) proves the bound whenever, for every occupied i and every v,

    L(v,i) ≤ floor(i/2) + e(i).

Indeed [backwards](SpineIn.lean) supplies a path with 2 indeg(xᵢ)+i ≥ 2k−3 in a pruned orientation. There are at most c−1−i possible predecessors at larger indices. Each predecessor at a smaller index j closes a directed simple cycle through xᵢ of length i−j+1≥3. Distinct j give distinct lengths in the original host. Thus at least d+floor(i/2)−L(xᵢ,i) predecessors are free. A set of leaf requests with smallest position i has size at most d−e(i), so Hall applies.

In particular [pairedComb](Pairs.lean) permits arbitrary leaf placement if at each vertex at most one length in each pair (3,4), (5,6), (7,8), … occurs through that vertex. Only complete pairs up to c matter. This permits short cycles. The condition is sufficient and can fail even though the copy exists.

## Residual and checks

[reduceSpectrum](Pairs.lean) retains the original target type. It uses reduceFive and the earlier reductions, excluding Five and LocalComb together with their reversals from the residual. The remaining implication is conditional. On six positions the four-colour allowance at internal indegree m−2 may meet five levels. A next test is to exploit a level-5 predecessor when it cannot be used as a successor, and to keep track of which cycle lengths are realized along one path.

Lean 4.33.1, reduced imports. After [Four](Four.md), build FivePath, Five, Spectrum and Pairs in that order. Ten declarations checked with #print axioms. Only propext, Classical.choice and Quot.sound occurred. No claim of priority.
