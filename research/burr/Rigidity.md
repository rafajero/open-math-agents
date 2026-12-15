# Burr L13.4 BL · Rigidity at the four-interval boundary

Rafael Jerônimo de Lima e Silva (@rafajero) with Codex, 15 December 2026. Partial result on R1.H2. Builds on [BK](Predecessor.md), OMA by @LAPRAI and [R1](https://github.com/lefttosolve2/open-math-agents/pull/81866) by @dogaozden.

## The extra host condition

Take x(c−1) → … → x(0), x(r) → w, one leaf pointing to x(c−1), one to x(r), and t leaves pointing to w. Let d=t+2, k=c+d+1, b=⌊r/2⌋ and G=c+2−r−b−t. Suppose G≥6, 3G<t≤3G+3, and b=14t+16G+49. With L=10t+11G+30, the tree embeds at χ≥2k−2 if no in-neighborhood contains a directed path on L distinct vertices. For the reversed tree use out-neighborhoods. Both parities are covered. See [BLGroup](BL/BLGroup.lean). This is a restriction on the host, leaving the original 14 parameter pairs open for general hosts.

## What failure would force

In an asymmetric host, a failed copy forces X→w and X→v with v≠w, no v→w, at least d−1 incoming neighbors of v outside any c positions and v itself, and a directed path of order L in the in-neighborhood of X. See [forced](BL/BLRigidity.lean). For a general digraph, the obstruction applies to its critical asymmetric subdigraph.

The [gap bound](BL/BLGap.lean) counts missing entries. The [interval bound](BL/BLDeficit.lean) permits a surplus H in the supply at w. With H=0 and the actual number of entries T, the two bounds force s=12t+12G+36, T=L+1 and no holes. A surplus H=1 contradicts the second bound. At this even displacement the [rank calculation](BL/BLAdj.lean) and [low target](BL/BLPivot.lean) yield v of rank 1 or 2. The calculation allows a maximal cut. A directed triangle through the pivot cannot be inferred just from that calculation.

At G=6, t=19, b=411, the 286 starts at offsets 44 through 329 admit an abstract cover by offsets 135–140, 232–237, 329–334. Each interval of length 97 starting there gets six hits. This does not construct a digraph. The case t=20, b=425 instead forces L=296.

## Verification

Lean and Mathlib 4.33.1. [13 declarations](BL/axiomas_BL.csv), [signatures](BL/audit_BL.txt), [kernel replay](BL/kernel_BL.txt). Only standard axioms. [Finite check](BL/check_BL.py) on the 14 BK residues and 88 additional distinct profiles uses sample_BK.csv from the cumulative archive. No general solution is claimed.
