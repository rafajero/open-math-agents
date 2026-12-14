# Burr L13-X · Distance six and moving the fork

Partial progress on [R1.H2](https://lefttosolve.com/p/opg-oriented-trees-in-n-chromatic-digraphs.R1.H2). This extends [Notch](Notch.md). Neither the general one-fork family nor the main conjecture is settled here.

## Results at the original threshold

Take a directed path x(c−1) → … → x(0), add x(r) → w with 1 ≤ r < c and attach d new leaves pointing to any of the c+1 base vertices, with repetitions allowed. Write k=c+1+d, a=c−1−r and h=⌊(r−1)/2⌋. The host is any finite digraph of underlying chromatic number at least 2k−2. Embeddings only need to preserve arcs. The conclusions include simultaneous reversal of every arc.

* **Distance six** is covered without restrictions on a, d or the leaf targets. Combined with earlier work this covers 1 ≤ r ≤ 6 and, independently, a ≤ 3 for all r. See [Offset.lean](Offset.lean), especially six, allLoads, embed and embedDual. For arbitrary r ≥ 4, the stronger assumption χ ≥ 2k−2+2g suffices whenever r ≤ 2g+6. One can take g=max(0,⌊(r−5)/2⌋). See extra and extraDual.
* **Arbitrary distance with concentrated loads.** In [Trail.lean](Trail.lean), suppose all requests are at w, with at most one exception at the source x(c−1). Let A be a+1 if that exception exists and a otherwise. Let T count requests at w. Thus A+T=a+d. It suffices that 2A ≤ r+3 or A+T+1 ≥ 2h. The first alternative uses Ascent with a source leaf, after shortening the path when necessary. The second uses a variable displacement. In particular T ≥ max(0,h−4) suffices for all A. Indeed failure of the first condition gives A ≥ h+3. See single, concentrated, exactFit, embed and embedDual. The Lean Shape predicates here start at r=3. Earlier Fork and Bridge results handle 1,2.
* **Hall test.** Keep the prices in [Notch](Notch.md). For r ≥ 6 and 0 ≤ n < h count all requests with price exceeding n, except that when r=2n+4 count only those at w. If this count plus n is strictly less than d plus one when the source is free, or strictly less than d otherwise, there is a copy. See Offset.Test, pack and packedFree. The earlier odd test remains an alternative. Short arms use the previous results.

Both reduce theorems are conditional. Trail.reduce adds the new exclusions to Offset.reduce, which extends Notch.reduce. Their remaining hypotheses cannot be dropped on the evidence here.

## The even boundary

Retain a ranked frame as in Notch. Choose minimum pivot rank, then minimum rank at x(1). Replace x(0) with a rank-one exit of x(1) avoiding w whenever possible. For a failed Hall set of size d+g−n, write S for the internal certified predecessors at cutoff t for any of its targets. Then 2c+2n ≤ 2|S|+t+1. At r=2n+4, r ≥ 6, a path target cannot fail this way.

1. The rank cap and exclusion of the target give t ≤ r+1. At t=r or r+1 the initial two or three positions, respectively, are missing. Every remaining path position except the target must send to it. This forces an impossible reverse arc or a shortcut giving a smaller pivot. See upperCut.
2. The target and its successor are missing. For x(0) use x(2) as the second omission after deriving rank above one. Thus t ≥ r−3. At t ≤ r−2 every other vertex sends. For x(0) and x(1) rebuild from x(3), with the edge from w preventing collision with the first descent. Otherwise x(0) and w both have rank at least r−2. A second lower exit of x(1) cannot have rank one by the choice of x(0). The extra exit at x(r−1) now allows a lower pivot or a smaller rank at x(1). See repair, lock and lowStart.
3. At t=r−1 there are at most three omissions. The first position is missing. If the target is x(1), x(r−1) cannot send and repair applies. For x(2) a forbidden shortcut is forced. For higher indices x(1) and w have ranks at least r, again ruled out by lock. See rigid and isolated.

At r=2g+6, if a source leaf exists, failure of the test leaves precisely one such request and every other request at w. With a free source, shorten the path by one vertex and make the removed vertex a leaf. This preserves k. For the exceptional concentrated load take c+2d+4 path positions. Minimize pivot rank **among frames with tip rank below 2r−1**. At cutoff at least r−1 at most one earlier position can qualify, by changing the pivot. The resulting count would require cutoff at least 2r−3. At that value no earlier position can qualify by an immediate descent. Thus the cutoff is at most r−2. At most two positions of the first r miss w and the total indegree is at least c+d−3. A five-position window then finds a pivot with d−1 predecessors free after using one additional position for the source leaf. See earlyCount, charge, window, tipOnly and loaded.

## Variable displacement at the exact threshold

The same cutoff proof works for arbitrary r at a fixed tip with one source leaf. In the notation above the enlarged path uses K=r+A+1 positions and needs T further predecessors of w. One can search shifts 0,…,L where L=2T+A+1. Each usable shift j has position j+r pointing to w. If no shift succeeds, every such K-position window contains at most h misses because the indegree is at least K+T−h−1. See Trail.fee and external.

Write p(j) for the number of hits strictly before j. While p(j)<T maintain both inequalities

    L−j ≥ 2(T−p(j))+h
    L−j ≥ (T−p(j))+2h.

The non-short case gives K ≥ 3h and K ≥ r+h+2. Put b=T−p(j). If b ≤ 2h seek a jump of length b+h through b+2h. Otherwise seek a jump of length 2h through 3h. A usable shift exists in the indicated interval. Take the last usable shift up to the upper endpoint. If it falls before the lower endpoint, the next h+1 positions after its pivot are misses inside its window. In the short jump case the old window already supplies the remaining b hits before the new start. In the other case the gain is at least the jump length minus h, preserving both inequalities. Maximality finishes the proof. See walk and supply.

## Limits and reproducibility

Run python3 check_offset.py alongside check_notch.py and check_ascent.py with assertions enabled. Of 196,836 nonempty supports with one leaf at each selected target, 7 ≤ c ≤ 13 and 4 ≤ r ≤ c−3, the evaluated criteria accept 190,990 (Notch), 194,336 (Offset) and 194,338 (Trail including Offset). These are direct tests of sufficient conditions for the given indexing. Other results and reindexings may overlap. No estimate of the unresolved fraction follows. The 302,500 diagnostics also include repeated loads and the following two limits.

* In locked(7,4) the requests are at x(8) and x(11). There are three capped frames, with exactly one of minimum pivot rank 11. Its x(8) has no free predecessor. Choosing rank 12 instead allows the embedding. Each positive rank above one has a unit descent and two lower exits, and the local reserve inequalities hold. Removing the four vertices of the first component indexed by 3, 5, w and the target, together with the rank-five vertex of the second chain, leaves a forest. Thus seven colors suffice. This example only rules out extending the minimum-rank argument mechanically. In fact absorbing the source leaf into the spine brings this tree within Jump.concentrated. There are 68 finite fixtures of this kind.
* In edge(9), r=19, a=11, d=5, K=32, L=21 and T=4. Hits are positions 9 through 31 and 41 through 43. There are 26 hits as required, yet no admissible shift leaves four outside. This binary word tests the counting implication alone. It is not a graph counterexample.

Lean 4.33.1 compiled the 25 modules and the two consolidated files, which import Notch and Offset respectively. All 44 printed axiom reports match and use only propext, Classical.choice and Quot.sound. The local replay uses reduced imports in the two reference statements with placeholder mains outside the dependency closure. Compare the earlier repo results, Mathlib Combinatorics.Hall.Finite, the available problem boards and the abstracts of [2402.19351](https://arxiv.org/abs/2402.19351) and [2609.18175](https://arxiv.org/abs/2609.18175). No priority claim is made.
