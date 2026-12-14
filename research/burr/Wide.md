# Burr L13-L · arbitrary fork position and a Hall bound

Partial result for [R1.H2](https://lefttosolve.com/p/opg-oriented-trees-in-n-chromatic-digraphs.R1.H2). Let a directed path on c vertices run from x(c−1) down to x₀. Add xᵣ → w, where 1 ≤ r < c. Attach d new leaves, each pointing to a vertex of this base, including w if desired. Put k = c+1+d and let q be the number of distinct attachment vertices.

**Theorem.** Let h be a nonnegative integer. If d = 0 or q+4h ≥ 2r+4, every finite digraph of underlying chromatic number at least 2k−2+2h contains this tree and its global reversal.

At h = 0 this proves the Burr threshold for unbounded r with at least 2r+4 occupied positions, as well as for the bare fork. For any nonempty profile one can take h = max(0, ceil((2r+4−q)/4)). For small r the earlier ForkBound and ThirdBound have stronger conclusions. The sparse case at the exact threshold remains open here. No claim of priority.

## Ranking

Prune opposite pairs. Set m = c+d+h−2. Use the stages of ThirdPool with two changes.

1. Every vertex of rank j+1 ≥ 2 has an edge to rank j **and** two distinct successors of positive rank at most j. When raising along a tight edge, the two lower witnesses increase by at most one. When starting a rise on a tie, use the tied vertex and the old lower witness. At rank one require two tied successors to start a rise.
2. Write P(t) for the unmarked vertices together with those above t. For each marked v require some t below its rank with 2|N⁻(v) ∩ P(t)| + t ≥ 2m+1. Once stage t closes, a zero vertex with the required successors at level t satisfies the opposite inequality with upper bound 2m. Later rises preserve the ranks through t and do not move positive higher ranks down.

If all ranks are below c+r−1, color rank one with three colors and the remaining ranks with one color each. For a zero vertex x let b count its unmarked predecessors. If there is at most one marked successor, total indegree is at most m and the budget follows. Otherwise let j be the highest marked successor rank. Its two witnesses exist, so 2|N⁻(x) ∩ P(j)| + j ≤ 2m. All adjacent marked vertices through j cost at most j+2 colors **together**, regardless of orientation. The higher marked predecessors are charged separately. At least 2b+1 colors remain in a palette of 2m+3. Use biPaint for the list extension. This contradicts the threshold. See WidePool, WideRank and WidePaint.

## Choosing the fork

Trace to rank 2r. Take the immediate successor of rank 2r−1 and a different lower successor z. If z has rank below r, use it as w and follow the immediate successor for the required r vertices. Otherwise continue through z and use the immediate successor as w. Even if both start at the same rank, the paths descend strictly after the first step. The c path ranks are distinct and at most c+r−1. See WideFork.

## Accounting for the requests

Let B be the c+1 base images. For a nonempty subset of leaf requests J let S be its set of targets in B and U the union of their available predecessor lists outside B. Put n=|S|. For x in S with certificate t, write I = N⁻(x) ∩ P(t). The number of members of I in B is at most c+r−t by the distinct path ranks and the one extra tip. It is also at most c+1−n plus the indegree of x in S. Add both bounds and use the certificate to obtain

    2m+n ≤ 2|U|+2c+r+indeg_S(x).

Choose x with twice its indegree at most n−1, by orientation. Thus 4m+n+1 ≤ 4|U|+4c+2r. If |U| < |J|, then n+4(d−|J|)+4h ≤ 2r+3, contradicting q ≤ n+d−|J| and the theorem hypothesis. Apply the finite Hall theorem. See WideHall and WideFinal. The conditional reduction Wide.reduceWide keeps the original Burr statement and assumes the still-open residual.

## A limit of this construction

Run python check_wide.py. This verifies a tournament on 16 vertices at the exact threshold for c=7, r=3, d=1 with a leaf at x₄. Its labels meet the stage-1 conditions with m=6. The only consecutive descending path with a free exit uses 9,8,7,6,5,4,3 and w=2. Every predecessor of 7 is then occupied. Allowing skips gives a valid copy, for example 8,6,5,4,3,2,0 with w=7 and incoming leaf 1. This obstructs simply removing the Hall hypothesis for a fixed ranking. It does not refute the conjecture or rule out a different ranking. Stage maximality is not claimed.

## Verification

Compile WidePool, WideRank, WidePaint, WideFork, WideHall and WideFinal after ThirdBound. Lean 4.33.1 with the local reduced statement imports. All 18 printed axiom lists contain only standard axioms or are empty. Reuses traceRank, biPaint, internalBudget, Density.pruneHost and Mathlib finite Hall. The public Burr and R1.H2 boards were checked alongside the earlier Fork and Third arguments.
