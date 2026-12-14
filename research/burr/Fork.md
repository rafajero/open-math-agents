# Burr L13 · two terminal branches and unrestricted incoming leaves

Partial result for [R1.H2](https://lefttosolve.com/p/opg-oriented-trees-in-n-chromatic-digraphs.R1.H2). Let c≥2 and d≥0. Take the c-vertex path x_(c−1) → … → x₁ → x₀ and add x₁ → w. Attach d incoming leaves to arbitrary vertices among the c+1 already present, including w and x₀. For k=c+1+d, underlying chromatic number at least 2k−2 in any finite digraph forces an injective arc-preserving copy. Reversing every arc works as well. The extra arc has its tail next to the sink. Its position is essential to the argument.

[ForkBound](ForkBound.lean) gives the exact shape by a bijection preserving all target arcs. Theorems Fork.embed and Fork.embedDual are unconditional for these shapes. Fork.reduceFork has the type of the original Burr conjecture after assuming the outstanding residual. It keeps the exclusions from reduceAllLoads and excludes both new orientations. The residual remains open.

## Why a double choice is possible

Prune to an orientation. Set m=c+d−2. Use the certificates of [Stage](Stage.md) with this m. At stage s a vertex of positive rank i has some t≤s with t<i and at least m+1−t predecessors of rank zero or above t. Require an arc to rank i−1 whenever i>1. **At rank 2 require two different successors of rank 1.**

* [ForkPool](ForkPool.lean) enrolls an unmarked vertex at rank s+1 when its certificate with t=s holds and it has the required successors. At s=0 no successor is required.
* [ForkRank](ForkRank.lean) raises a vertex at rank s+1 if it points to a vertex at the same rank, requiring two such neighbors if s=0. Raise recursively every vertex pointing to a raised vertex from exactly one rank higher. The initial witnesses stay put. Every other raised vertex ends at rank at least 3 and only needs one witness. Every unchanged vertex keeps all the witnesses it used. Raising the vertices preserves all earlier certificates.

If no admissible ranking reaches c, at each stage maximize the sum of ranks subject to the stage conditions. Both operations strictly increase this sum. Their impossibility passes the conditions to the next stage, as in the earlier single-path argument with two changes. First, rank 1 now induces maximum outdegree at most one. Second, the bound on outgoing rank j from a zero vertex applies at j=1 only if it sees two distinct successors there.

## Color budget

At stage c rank 1 takes at most three colors by the average degree bound in every subset. Ranks 2 through c−1 each take a fresh color. For an unmarked vertex let b count unmarked predecessors. Total indegree is at most m. Marked predecessors therefore cost at most m−b colors. When b<m, all marked successor ranks are at most m−b, costing at most m−b+2 colors. When b=m, no rank above 1 is possible for a successor, and at most one rank-1 successor exists. From 2m+3 colors at least 2b+1 remain in either case. The list-coloring argument biPaint applies, contradicting χ≥2m+4=2k−2. See [longFork](ForkPaint.lean).

## Paying for the extra terminal

Trace a rank-c witness path down to rank 2. Name its two rank-1 successors y and w so that w does not point to y. Put y at x₀. After excluding the entire c+1 vertex base, each path vertex has at least d available predecessors.

* If t≥1, w was already excluded from the reserve by rank. Of the c path vertices, at most c−t−1 can be counted predecessors.
* If t=0 and w points to the vertex, it is not the sink. Its outgoing path edge excludes another potential predecessor. Otherwise w costs nothing.

The extra terminal w has at least d−1 available predecessors by counting. See [splitPair](ForkSlots.lean). If all leaves are requested at w, swap the terminal labels. Now any nonempty subset of requests either includes a path request, with d available vertices, or consists of at most d−1 requests at w. Hall finishes the embedding. Neither disjointness between lists nor an extra color is assumed.

## Limit and verification

[ForkLimit](ForkLimit.lean) checks why simply moving the double requirement up to rank 3 breaks the raising rule. On 2→1→0 take ranks (1,1,2) in vertex order 0,1,2. Raising vertex 1 and its dependent 2 gives (1,2,3). Vertex 2 has just one successor of rank 2. This is a counterexample to preservation of the proposed invariant only. A next step is to allow one continuing branch and a separate spare successor that does not need a full continuation.

Lean 4.33.1 with the reduced imports already used for AllLoads. Compile ForkPool, ForkRank, ForkPaint, ForkSlots, ForkBound, ForkLimit in order. All 16 audited declarations depend on at most propext, Classical.choice and Quot.sound. Reused traceRank, missTwo, cheap, biPaint and Mathlib's finite Hall theorem. Checked the visible Burr boards, local SimpleGraph sources and related work [2402.19351](https://arxiv.org/abs/2402.19351) and [2609.18175](https://arxiv.org/abs/2609.18175). No priority claim.

Run python verify_fork.py. For c=2 through 12 and d=0 through 6 use 32 seeds per pair. Half the hosts are tournaments, half are orientations of the join of a five-cycle and a clique of order 2k−5. Both have chromatic number 2k−2. All 2,464 tests passed, including 562 terminal swaps. In 23 tests w had only d−1 predecessors off the base. These tests exercise the construction independently of the universal Lean proof.
