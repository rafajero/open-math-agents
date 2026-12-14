# Burr L13-K · branching two edges before the sink

Take the directed path x(c−1) → … → x₂ → x₁ → x₀ with c ≥ 3 and add x₂ → w. Attach d distinct new leaves by arcs pointing to the path or w. If d > 0 require at least one to point to the path. For k = c + 1 + d, every finite digraph of underlying chromatic number at least 2k−2 contains this oriented tree and also its global reversal.

ThirdBound.lean gives Third.embed, embedDual and reduceThird. Shape uses a bijection on vertices and permits subgraphs. The residual assumption in reduceThird remains open. This covers every placement of incoming leaves on the path, including the middle and sink cases left open in L13-J for a single extra outgoing leaf. L13-J separately allows multiple outgoing leaves at the source of a three-vertex path.

## Proof

Prune opposite pairs. Set m = c+d−2. Adapt the staged ranking from ForkBound. Rank two needs two successors of rank one. Rank three needs a successor of rank two and a different successor of rank one or two. Higher ranks only need the preceding rank. The untie step propagates a rank increase along tight arcs. A rank-two vertex raised along such an arc keeps two successors of ranks at most two. For the coloring contradiction, two or more positive successors suffice to certify the new condition at their highest rank. This gives a vertex of rank at least c and the predecessor bounds in Safe.

Trace down to rank three. Choose the last two vertices and w jointly. If the branching vertex has no rank-one successor, choose two rank-two successors so that w does not point at x₁. Otherwise use a rank-one spare, choosing x₀ among two successors of x₁ and exchanging choices if needed. In both cases w → x₀ implies that x₂ does not point to x₀.

For xᵢ, some t ≤ i gives at least m+1−t predecessors in the pool of ranks zero or above t. At most c−t−1 path vertices contribute. If w also contributes, one further path vertex cannot contribute. At i=0 use x₂. At i>0 the choice rules force t<i, so use x(i−1). Thus d external predecessors remain. At w the corresponding count guarantees only d−1. Hall follows since every set of requests either touches the path or has size at most d−1.

## Boundary and reproduction

The spare may have all eligible path vertices as predecessors. The count alone does not settle the case d>0 with every request at w. A single extra outgoing leaf in an arbitrary internal position is still open in this approach.

After ForkBound, compile ThirdPool, ThirdRank, ThirdPaint, ThirdSlots, ThirdPair and ThirdBound in order. Lean 4.33.1 with local statement imports. All 15 printed axiom lists use only standard axioms. The matching argument uses Mathlib's finite Hall theorem.
