# Burr L13.4 BM · Replacing the lower arm and bounding the density of starts

Rafael Jerônimo de Lima e Silva (@rafajero) with Codex, 15 December 2026. Partial result on R1.H2 following [BL](Rigidity.md), OMA by @LAPRAI and [R1](https://github.com/lefttosolve2/open-math-agents/pull/81866) by @dogaozden.

## The remaining cut

Take x(c−1) → … → x(0), x(r) → w, 3≤r<c. There are p incoming leaves on the path, q at its source and p−q at its pivot, plus t incoming leaves at w. Set k=c+1+p+t, b=⌊r/2⌋, G=c+p−r−b−t. Assume χ≥2k−2 throughout.

For p=2, q=1, G≥6, 3G<t≤3G+3 and b=14t+16G+49, put J=10t+11G+31. In an asymmetric digraph a failed embedding forces a vertex X of indegree exactly J. In the ranked witness all its incoming neighbors have higher rank. The only admissible pivot cut is f(X)−1, with f(X)=2r−1+12t+12G+36. See [maximumCut](BM/BMCut.lean).

The low target from BL pays for all but one of the leaf requests. Any external pivot donor would suffice by the list argument. This forces an outgoing arc to rank r+2 or r+3. A unit descent from there replaces the lower arm and frees all its previous vertices. The [two applications of the list argument](BM/BMArm.lean) leave only upper path vertices as donors. The exact count and cut follow by comparing with the saturated budget.

For a digraph allowing opposite arcs, it suffices that at each vertex either the total indegree is below J or the number of incoming arcs without their reverse exceeds J. Removing one direction of each opposite pair preserves this gap and the underlying graph. For the reversed tree apply this to outgoing arcs. See [DegreeGap](BM/BMDegree.lean). The original two boundary cases have J=287 and 297, respectively. We have not excluded the maximum cut.

## No upper bound on b under a neighborhood restriction

Let G≥1. For 1≤q<p assume b≥p+1 and p−q≤t+q. If q=0 and p≥1, replace (c,p,q) by (c−1,p+1,1) for this test, preserving b,G,k. If every in-neighborhood contains no directed path of order L, the following ranges suffice.

| L | Range |
|---|---|
| 6 | t≤4G |
| 4 | t≤5G |
| 3 | t≤7G |
| 2 | all t subject to the leaf budget |

For the reversal impose the corresponding out-neighborhood condition. See [Sparse.Band](BM/BMFit.lean), [Free](BM/BMFree.lean) and [contain](BM/BMGroup.lean). Both parities of r are allowed.

A block of N positions has at most N−⌊N/L⌋ starts since each disjoint block of L misses one. Use this both in the full window of width s and in each interval removed in [packedHoles](BM/BMPack.lean). For M=4,5,7 and L=6,4,3 respectively, a number Y of starts satisfying Y≥N+⌈s/2⌉+2 and Y+⌊s/L⌋≤s must exceed (M−1)(N−⌊N/L⌋). Thus M disjoint intervals charge at least MG≥t. At L=2 the two bounds on Y already contradict one another.

## Scope and verification

The 14 BK residuals pass the conditional test at L=6. All 14 remain open without restrictions on the host. Lean and Mathlib 4.33.1, [23 declarations](BM/axiomas_BM.csv), [signatures](BM/audit_BM.txt), [kernel replay](BM/kernel_BM.txt), standard axioms only. The [302 checks](BM/check_BM.py) use sample_BL.csv from the cumulative archive. These check parameters, not host graphs.
