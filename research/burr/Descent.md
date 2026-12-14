# Burr L13-Y · A fork with unrestricted loads on the lower path

Partial progress on [R1.H2](https://lefttosolve.com/p/opg-oriented-trees-in-n-chromatic-digraphs.R1.H2), following [Offset and Trail](Offset.md). The full one-fork case and the main conjecture remain open in this work.

## What is covered

Take the path x(c−1) → … → x(0), add x(r) → w with 1 ≤ r < c, then add d leaves pointing to any of the c+1 base vertices, repetitions allowed. Write a=c−1−r and k=c+1+d. The source of the path is x(c−1). The host is any finite digraph whose underlying simple graph has chromatic number at least 2k−2. Extra arcs are allowed.

[Descent.lean](Descent.lean) imports Trail. The predicates in Descent.embed and embedDual start at r=3 and include global reversal. Fork and Bridge cover r=1,2. Combining the new results with the earlier ones gives the following sufficient conditions.

* If all new leaves point to x(i) with i≤r, there is no restriction on r, a or d. This includes arbitrary multiplicity at the pivot x(r). See Down, fit and exactFit.
* For arbitrary placements, including w, the previous range r≤6 or a≤3 is extended by a=4 with r≥11 and a=5 with r≥15. If the source receives no leaf, a=4 also works for all r, a=5 for r≥11 and a=6 for r≥15. See all.
* At a=4 with r=9,10, the only pattern left by fringe45 is one request at the source and all other requests at x(r+1), with at least one other request. At a=5 with r=13,14, the other requests can be split between x(r+1) and x(r). These exceptions describe a limit of the sufficient result. They make no claim of non-embeddability.

The conditional theorem Descent.reduce applies Trail.reduce, using the new embeddings to exclude Shape in both orientations. A proof of the remaining premise would still be needed for Burr.

## How the lower path is protected

Work inside an oriented critical subgraph, as in Relay. Maintain a path p with positive, strictly increasing ranks f(p(i)) as i increases. Protect the branch vertex w from the selected path up through the a steps above the pivot. A longer continuation can be used for the later choice of the upper path. On the lower portion rebuild by taking the least rank that allows the descent to finish. If i+1<j<r and p(j) sends to p(i) with H=f(p(i))≤r, then H<j. See least, rebuild and ranked.

Minimize pivot rank among these choices. If j<r and f(p(j))>r then p(j) has at most c out-neighbors. Indeed, a spare successor outside the rebuilt base allows p(j) to be the pivot. The translated upper path and fresh descent give a smaller pivot rank. In this case criticality supplies d free predecessors by Lower.high.

For H≤r and a cut t<H, let M be the number of internal predecessors of p(i) of rank zero or greater than t. The shortcut condition bounds M by

    min(max(i−1,0), H−1−t) + a + 2 + P,

where P=r−H for H<r and P is the indicator of i+1<r for H=r. The terms count earlier senders, the upper arm, the next path position, the tip and the remaining senders up to the pivot. Consequently 2M+t≤2c. These bounds hold even if the upper arm and the tip are replaced while keeping the lower portion. See count and below.

A certified indegree I with 2I+t≥2m+1 now gives at least d−1 free predecessors for m=c+d−2, or d for m=c+d−1. Use the former stage with a longer upper path if there is a pivot request. Lower.choose gives the pivot d free choices while the other requested positions retain d−1. With no pivot request, use the Ascent stage and minimize again. Its surcharge vanishes for these low ranks. Thus every strict lower target gets d choices. Hall's condition follows by taking the union of any subfamily. See pivot, full and fit.

## Combining the two list estimates

With no request at w, one can also use a fixed upper path. Assign each request a price of 1 below the pivot, floor((a−1)/2) at the pivot and floor((c−i)/2) above it, for a≥1. Each list then has size at least d minus its price. It suffices that the sorted prices do not exceed their zero-based positions. See Mixed and combine.

Let S be a nonempty set of s source requests. The following inequalities suffice for arbitrary remaining requests, including w.

    2a ≤ r+1,  a ≤ 2s+3,  3a ≤ r+2s+2,  4a ≤ r+2s+3.

Under these bounds [Ascent](Ascent.md) charges zero on S and at most s+1 everywhere. If any further request costs at most s, splitCost schedules that request between S and the rest. Otherwise use the mixed estimate for every target. If the source is free, shortening the path by one converts the removed source to a request at the new source without changing k. See band, fromBand, exactFit and all.

Relax just the last inequality to 4a ≤ r+2s+5. Outside S one more request cheap enough in either estimate suffices. If every outside request is expensive in Ascent, none is at w. In the mixed estimate every price is at most s+1, and a price above s among these requests is possible only at x(r+1) or, for a=2s+3, at x(r). Thus a single outside request away from this set suffices. This argument chooses one construction globally. It never combines lists from two different embeddings. See eitherCost, edge and fringe45.

## Verification and next case

Lean 4.33.1 checks the same 25 declarations in the consolidated file and the 14 modular sources. All axiom reports are subsets of propext, Classical.choice and Quot.sound. The reference statements have reduced imports and placeholders outside these dependency closures.

Run [check_descent.py](check_descent.py) with assertions enabled alongside check_offset.py, check_notch.py and check_ascent.py. The 1,305,652 finite tests include 196,836 nonempty unit-load supports with 7≤c≤13 and 4≤r≤c−3. For this indexing the sufficient test goes from 194,338 accepted supports in Trail to 195,416 in Descent. Earlier results with different encodings may overlap. The test also checks repeated requests and abstract sender counts. Removing the shortcut condition already fails for i=0, H=r, t=r−1 and all other base vertices sending to x(0). This is only a local obstruction to the count.

For a=4, r=9,10 and 2≤d≤100 the cluster above is missed by both direct tests, even after absorbing the source request into the path. A promising next step is to exploit the forced high senders at x(r+1) in Ascent.missing, looking for a replacement that keeps one source request available. For r=7,8 and larger a other distributions also remain.

Checked the main and subsidiary boards, the earlier results including Jump, Arm, Lower, Ascent, Notch, Offset and Trail, Mathlib Combinatorics.Hall.Finite and the abstracts of [2402.19351](https://arxiv.org/abs/2402.19351) and [2609.18175](https://arxiv.org/abs/2609.18175). No claim of priority.
