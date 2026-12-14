# Burr L13 · all distributions of incoming leaves on a directed path

Partial result for [R1.H2](https://lefttosolve.com/p/opg-oriented-trees-in-n-chromatic-digraphs.R1.H2). Fix c≥1 and d≥0 with k=c+d≥2. In every finite digraph D with underlying chromatic number at least 2k−2 there is a directed path on c vertices **each with at least d distinct predecessors outside the path**. Choose the path before specifying where the leaves go. The d-element sets need not be disjoint.

Consequently every tree obtained by attaching d leaves pointing into arbitrary vertices of the path embeds. In particular all d may be at the source. Reversing every arc works too. There is no spacing, host sparsity or closure hypothesis. This settles the distribution issue in [Turn](Turn.md). Arbitrary changes of direction and branching beyond this family remain open here.

## The proof

First keep a single orientation of each underlying edge. Write m=k−2 and write N⁻(x) for the predecessors of x. Ranks are natural numbers, with 0 meaning unmarked. Every vertex of rank i>1 points to some vertex of rank i−1. Write B for the unmarked vertices and P(t) for the vertices of rank zero or strictly above t. At stage s every marked vertex x has a certificate

    0 ≤ t ≤ s,   t < rank(x),   |N⁻(x) ∩ P(t)| + t ≥ m+1.

A rank at least c solves the problem immediately. Trace the witnesses down to 1 and take the final c vertices, one at each rank 1 through c. For the vertex with certificate t, of those c vertices only c−t belong to P(t), including the vertex itself. There are no loops. At least (m+1−t)−(c−t−1)=d predecessors remain outside. This includes rank 1, the sink. See [roomOutside and stocked](StagePath.lean).

Suppose therefore every admissible ranking has maximum less than c. Starting with zero ranks, at the start of stage s require the following in addition to the certificates and path witnesses.

* No arc joins equal positive ranks at most s.
* For s>0 every x in B has total indegree at most m.
* If x in B points to a vertex of positive rank j<s, then |N⁻(x) ∩ B|+j ≤ m.

Maximize the sum of the ranks subject to those conditions. The bound by c ensures a finite maximum. The next two operations preserve all stage-s requirements and strictly increase the sum, so both are impossible at a maximum.

1. Enroll an unmarked x at rank s+1 when |N⁻(x) ∩ P(s)|+s ≥ m+1 and x points to a vertex of rank s. At s=0 omit the arc requirement. Use t=s for x. Every earlier P(t) can only grow under increases landing above s. B can only shrink. Thus the old certificates and inequalities survive. See [StagePool](StagePool.lean).
2. For x→y at common rank s+1 raise x by one. Also raise every vertex reachable from x by stepping backwards along arcs from one rank higher, recursively. This leaves y unchanged. The new witness for x is y. Every other raised vertex can use the step that reached it. Unchanged vertices keep their witnesses since any vertex relying on a raised witness would itself have been raised. See [untie](StageRank.lean).

Thus equal ranks through s+1 are separated. At s=0 inability to enroll gives the total indegree bound. At s>0 inability to enroll gives the new inequality for j=s since B is contained in P(s). This proves the induction to stage s+1. Only the three displayed stage conditions, certificates and witnesses are carried between maxima. Individual vertex ranks need not be fixed across the maximizations.

At s=c color every marked vertex by its rank minus one. For x in B put b=|N⁻(x) ∩ B|. Its marked predecessors cost at most m−b colors. Its marked successors have ranks at most m−b, so they too cost at most m−b colors. Of 2m+1 colors at least 2b+1 remain for x. These lists color B. Indeed every nonempty subset U of B has at most the sum of b over U internal edges. Some vertex has degree in U at most twice its own b. Remove it and color it last. This contradicts the chromatic threshold. Lean uses [biPaint](MixedPaint.lean) in [longStage](StagePath.lean).

Finally each of the d leaf requests has at least d available vertices. Hall gives the injection. [AllLoads](AllLoads.lean) uses the earlier CombEdge with a bijective relabelling preserving target arcs. Theorems allLoads and allLoadsDual prove the two directions of orientation. Theorems coversTurns, coversFour, coversFive and coversLocal subsume earlier sufficient conditions. The conditional reduction reduceAllLoads removes these cases from the residual and preserves the type of the original conjecture. It still requires the residual as a premise.

## Checks

Lean 4.33.1 with the reduced imports of the preceding work. After SpineIn and TurnBound compile StagePool, StageRank, StagePath and AllLoads in that order. Sixteen declarations checked with #print axioms, just propext, Classical.choice and Quot.sound or a subset. We reused traceRank, biPaint, Density.pruneHost and Mathlib's finite Hall theorem. The public problem boards and the papers [Bessy et al.](https://arxiv.org/abs/2402.19351) and [Fan et al.](https://arxiv.org/abs/2609.18175) were consulted. No priority claim.

Run python verify_stage.py alongside verify_turn.py. For each of 1,749 profiles failing the rotation test, it reconstructs the previous obstructing tournament, finds a path without using the leaf locations, checks the uniform bound and places every leaf. All 1,749 passed. The selected path changed 1 to 7 vertices, exactly one in 365 tests. These counts refer to the algorithm's choices, not minimum distances. A further 232 tests have a regular tournament on 2m+1 vertices pointing into a new sink. Initially only the sink can be marked. All passed, with c from 2 through 30 and d from 1 through 8. Finite tests illustrate the construction. The Lean theorem quantifies over all finite hosts and all c,d in range.
