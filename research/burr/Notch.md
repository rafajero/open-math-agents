# Burr L13-W · Fork distances four and five

Partial result for [R1.H2](https://lefttosolve.com/p/opg-oriented-trees-in-n-chromatic-digraphs.R1.H2), extending [Ascent](Ascent.md). The full oriented-tree problem is still open in this work.

## Statement

Take the path x(c−1) → … → x(0), add x(r) → w and attach d new leaves, each pointing to any one of the c+1 vertices, with repetitions allowed. Write a=c−1−r and k=c+1+d. The image need only preserve the required arcs. In every finite digraph of underlying chromatic number at least 2k−2, this tree and its global reversal embed for **r=4 and r=5**, for all a and d. The cases 1, 2 and 3 were covered earlier. All locations, including w and the source x(c−1), are allowed.

More generally, for r≥4 it suffices to have χ ≥ 2k−2+2g with g a nonnegative integer satisfying r≤2g+5. In particular g=⌊(r−4)/2⌋ works. This bound uses extra colors starting at r=6. The next criterion also covers many larger r at the original threshold.

In [Notch.lean](Notch.lean), namespace BurrP1.Twin.Spine.Notch, see four, five, allLoads, embed, embedDual, extra and extraDual. The latter four work for digraphs after pruning opposite arcs, with Shape and ShapeAt allowing subsets of the prescribed arcs. Shape starts at r=3. The conditional theorem reduce retains a residual hypothesis and extends Ascent.reduce. It gives no unconditional proof of Burr.

## A sufficient test at the exact bound

For r≥5, a≥2 put h=⌊(r−1)/2⌋. Assign each request the price of its target.

* x(0), x(1) and w cost h.
* x(i) with i≥2 and i≠r costs min(h, ⌊(c−i)/2⌋).
* x(r) costs min(h−1, ⌊(a−1)/2⌋).

For every integer 0≤n<h, count requests of price greater than n. If r=2n+3, count only requests to w. Call this count B(n), including multiplicities. Put δ=1 if no request targets x(c−1) and δ=0 otherwise. If B(n)+n < d+δ at every level, embedding follows. For an empty source the shortening argument uses a≥3, with a=2 already covered by Ascent. See Test, pack, packedFree and exactFit. An alternative test, Schedule, sorts the prices from smallest to largest and requires price at index j to be at most j, starting at zero.

## Proof outline

1. Prune the host to an orientation. Use Wide.longFork with m=c+d+g−2. At a vertex of positive rank f(v), a cutoff t<f(v) certifies 2|I|+t ≥ 2m+1, where I consists of incoming neighbors of rank zero or rank greater than t. Ranks above one have an immediate descent and at least two distinct lower positive exits. At pivot rank 2r−1 take the second exit as the descending arm when its rank is at least r. Otherwise descend from the first exit and replace the last vertex if needed. This produces a frame with f(x(i))≤r−1+i. Minimize the pivot rank, breaking ties by f(x(1)).
2. Counting the internal members of I gives the price bounds in slots. A Hall violation with J requests has n=d+g−|J|. Every request in J must have price greater than n. At a failed target with internal count M we have 2c+2n ≤ 2M+t+1. At r=2n+3, r≥5, forced gives t<r and M≥c−1. The equality case t=r would force a forbidden shortcut or an arc back from the immediate successor.
3. In this extremal situation a path target other than x(0) must receive from all base vertices except itself and its immediate successor. At x(0) the other exception is x(2). For i≤1, use x(3) → x(i) and rebuild the last two steps, decreasing f(x(1)). Otherwise x(0) and w both have rank at least r−1. A second lower exit of x(r−1) outside the path would allow moving the pivot down by one. Inside the path the only remaining alternative is x(0), since any other such shortcut would give a smaller pivot. Descending from x(0) now gives a lower f(x(1)). This proves rigid and isolated. Only w can incur the extremal loss.
4. A free source can be turned into a leaf on its successor without changing k or r. With an occupied source and r=2g+5, the failed test forces one leaf on the source and all other leaves on w. Short arms use Ascent. For c≥r+4 the source has at least d choices in any frame of minimum pivot rank. If embedding fails, w has at most d−2 external choices. The count forces f(x(1))≥r, hence minimum pivot rank 2r−1. See peak and failsTip. Consequently the first c positions of the longer construction are also optimal.
5. Take c+2d+3 path positions. For the same w write P(j) when position j points to w. At least r−1 of the first r positions qualify and w has at least c+d−3 incoming neighbors in total. Pick the last qualifying b from r to 2d+r+2 with b+r−2 ≤ twice the number of hits before b. Either there are at least d+r−1 earlier hits or at most two hits among b,…,b+4. Indeed three hits would let the last of these hits improve b. In the first case at most r earlier hits occur in the new path. In the second, three path vertices cannot be incoming neighbors of w. Thus the c+1 positions starting at b−r leave at least d−1 external choices for w. The extra path vertex realizes the unique source leaf. See window, locate, shiftPath and tipOnly. This proves loaded. The even-distance bound uses unrestricted directly.

## Verification and remaining obstruction

Lean 4.33.1 compiled 21 new modules and the concatenated file importing Ascent. All 52 printed dependency lists agree and contain only standard axioms from propext, Classical.choice and Quot.sound. The reference statements in the local replay have reduced imports and two placeholder mains outside these dependencies. Use the same environment as Ascent. Run python3 check_notch.py alongside [check_ascent.py](check_ascent.py), assertions enabled. Its 265,368 finite records include a comparison on the same 196,836 nonempty subsets as before (one leaf per selected target, 7≤c≤13, 4≤r≤c−3). Ascent.eligible accepts 99,770 and Notch.eligible accepts 190,990. These are sufficient tests, and other earlier methods can overlap. The sample gives no estimate of progress on arbitrary sizes or multiplicities.

The function wall constructs 40 local examples. For r=6, a=4, d=2 with one leaf at the source and one at w, the path ranks begin 1,5,6,…,14 and w has rank 4. Each path vertex except x(0) points to w. A cutoff of 3 works at w. There are two capped frames and neither leaves a predecessor for w. The minimum pivot rank is 10, below the cap 11. A different fork on the extension works outside the cap. The graph satisfies the checked local rank and reserve conditions. It is acyclic and can be colored with few colors by separating the private sources and the common tip from the forest that remains. This is no counterexample to Burr. The next problem is to handle the one rank of slack at r=6 while controlling the misplaced leaves on a longer path.

The predecessor results, Mathlib's finite Hall theorem, the available problem boards and the abstracts of [2402.19351](https://arxiv.org/abs/2402.19351) and [2609.18175](https://arxiv.org/abs/2609.18175) were consulted. No priority claim is made.
