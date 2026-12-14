# Burr L13 · four spine vertices with arbitrary incoming leaves

Partial result for R1.H2. For any d ≥ 0, write k=d+4. In any finite digraph of underlying chromatic number at least 2k−2 there is a copy of the directed path 3→2→1→0 with d additional leaves directed to **any prescribed positions**. The statement holds under simultaneous reversal. Extra arcs are allowed. See [four and fourDual](Four.lean) for the precise relabelling by a bijection with Fin 4 ⊕ Fin d.

This removes the [spacing condition](SpineComb.lean) for this length. In particular [threeLeaves](Four.lean) settles the seven-vertex target in [Limit.shortfall](SpineExamples.lean) for every host of chromatic number at least 12. The old fifth path vertex is itself a third leaf pointing to 3. The failed fixed placement stays blocked.

## Choice of path

Prune loops and keep one orientation per adjacent pair. Put m=d+2. If any leaf points to 0, the old spacing bound holds automatically at all four positions. Otherwise [ready](Broom.lean) gives a single path with at least d external predecessors at **each** positive position. Hall now assigns all d leaves, even if the available sets overlap completely.

Let H comprise vertices of indegree at least m and B be its complement. A four-vertex path in H works because a positive position and its successor are excluded from its predecessors. Otherwise use maximal ranks from [SpineRank](SpineRank.lean) on reversed arcs inside H at threshold zero. They properly colour H with ranks 1 through 3, and each rank-3 vertex starts a three-vertex path in H.

For x in B charge twice its indegree inside B and the number of distinct colours among all its H-neighbours. The budget is 2m. If the internal indegree is at most d, the charge is at most 2d+3. Otherwise it is d+1 and all predecessors of x are in B. All its H-neighbours are successors. If one has rank 3, prepend x to its path. No predecessor of x is lost and all the other positive positions are in H. Otherwise at most two colours are charged. Thus if selection fails, [biPaint](MixedPaint.lean) would extend the colouring with 2m+1 colours, contradicting the hypothesis.

## Boundary and checks

For five spine vertices the same count can charge three colours when two are affordable, without a successor of rank 4. A second step in B may be necessary. This is a limitation of the estimate. The conditional theorem reduce retains the full target type and excludes both Four cases from the earlier residual. The residual remains open.

Lean 4.33.1, reduced imports. Build [SpineRemaining](SpineRemaining.lean) as in [SpineNotes](SpineNotes.md), then Broom and Four. Five declarations checked with #print axioms, only propext, Classical.choice and Quot.sound. This argument uses the previous colouring and Hall machinery. No claim of priority.
