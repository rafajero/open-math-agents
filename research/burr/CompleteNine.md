# Burr · L13.4 · AE · Removing the exception at r = 9 and a = 5

Partial result for [R1.H2](https://lefttosolve.com/p/opg-oriented-trees-in-n-chromatic-digraphs.R1.H2). This extends [AD](Complete78.md), using [AA](ForkBookings.md), its [tip lemma](TightTip.md), [AB](ForkReach.md) and [AC](FeeWindow.md). The statement of Burr on Left to Solve credits @LAPRAI.

## The family and the threshold

Take x(c−1) → … → x(0), x(r) → w, with c=r+a+1. Append d leaves pointing into this base. Write t for the number pointing to w, n=d−t and k=c+1+d. In F1, t≥1, at least one leaf points to x(c−1), and each request on the path has at least its price in strictly cheaper path requests, counting multiplicity. The price at i is 1 below r, floor(max(a−1,0)/2) at r and floor((c−i)/2) above r.

For r≥3, **any one** of the following conditions suffices to obtain an injective copy in every finite digraph of underlying chromatic number at least 2k−2.

* r≤8.
* a≤5.
* r=9 and n≥4.

Global reversal is allowed. The critical orientation reduction preserves the threshold and every retained arc belongs to the original host. Other sufficient conditions from AC remain available. F1 in general, R1.H2 and Burr remain open here.

The new work concerns r=9. When a=5, AD left only t=1, exactly two path requests outside {9,10}, and at least one inside. For n=3 these are exactly the 24 multisets {14,i,j,w} with i in {0,…,8,12,13,14} and j in {9,10}. Two requests at 14 are allowed. They all have k=20 and threshold 38. Larger n is handled uniformly below.

## A common base up to rank eight

Use the rank construction of AA and the extension of AB. Write m=c+d−2 and R=c+7. We only need a≥1 here. Take three extra ranks above R, then clip as in AB. The retained positive ranks allow descent by a unit step and at least two distinct positive lower exits at every rank above one. Choose an admissible frame of minimum pivot rank. This consists of the base with positive ranks, strictly increasing along the indices, path ranks bounded by r−1+i and tip rank at most R. With the pivot and tip fixed, minimize the ranks at positions 5,4,3,2,1 successively. AA only needed positions 4 through 1.

Let B be the base. AA supplies at least d−1 predecessors outside B at each position below r of rank at most 7 or at least r. The new point is the same lower bound at rank 8.

Suppose x=x(i) has rank 8 and at most d−2 external predecessors. Write I for all predecessors of x. Besides x itself, B contains another vertex outside I. This is x(i−1) when i>0. When i=0 use x(2), since a shortcut would improve the minimized path. Thus |I|≤m−1. The full rank certificate gives a cut q<8. Put P equal to the predecessors of rank zero or above q, S=P∩B, and let b be the number of distinct ranks among exits of x of ranks 1 through q. The inequalities used are

* 2|P|+q ≥ 2m+1, hence 2|S|+q ≥ 2c+1 and q≥3.
* |P|+|I|+b ≥ 2m+1, hence b≥3.

In fact |S∪{w}|≤c−2. Otherwise every path position except i and the other excluded position must send to x at rank above q. If i≤1, an exit distinct from w of rank strictly between 1 and 8 exists by b≥3. The shortcut from position 3 then improves the path, as in AA. For i≥2, position 0 has rank above q, so i≤4. The arc x(i+2) → x(i) permits skipping position i+1 and extending past position 0 by one lower exit distinct from w. This strictly lowers position i+1, which is now among the five minimized positions.

If w∈S then |S|≤c−2, q≥5 and b≥4. We can descend four steps from x avoiding w. For rank 6 at w, choose a first step of rank 4 or 5. For rank at least 7, the unit step to rank 7 cannot hit w because w → x. If w∉S then |S|≤c−3, q=7 and b≥5. Three steps suffice. For w of rank at most 5 take two unit steps then a lower exit avoiding w. For ranks 6 or 7 use b≥5 to step first to a rank at least 3 strictly below the rank of w. At larger ranks use unit steps.

Given such a descent of length L=4 or 3, a sender at position i+2 through L+1 would improve the minimized path by inserting a suitable suffix of the descent. Senders before i have distinct ranks above q and at most 6 since i−1 is excluded. Counting the remaining positions gives

    |S| + L + 1 ≤ c + max(6−q,0) + [w∈S].

In both cases this contradicts 2|S|+q≥2c+1. This proves the missing rank-eight bound.

The upper path bounds give d minus price as usual. Hall restoration now works whenever w has t external senders. It always has at least d−4, proving the claim for n≥4.

## When the tip has no free sender

In the remaining exception c=15, d=4 and t=1. Assume the initial frame has no external sender to w. The tight tip lemma with n=3 forces rank 8 at w, rank 9 at position 1, and P(h) → w for 1≤h≤14, where P is the prolonged path. The original rank at P(h) is 8+h for 1≤h≤17 by strict increase and the upper bounds.

Use P(2) through P(16) as the new path and reserve P(1) for w. The pivot P(11) sends to w. Let B' consist of w and P(1) through P(16). For 2≤j≤8, the old list at P(j) loses at most two vertices and thus retains at least one outside B'.

For 9≤j≤16, suppose 2≤h<9 and h+5<j. In the absence of a copy, P(h) cannot send to P(j). When j≤14 this follows from pivot minimality by the earlier backward-arc argument. At j=15 or 16 such an arc instead yields a copy directly. Use P(h) as pivot, P(j) as the new tip and P(j+1) as its leaf. Keep the upper arm through P(h+5) and rebuild the lower arm. At step s from position s+1 choose an exit of minimum retained rank greater than s. The new tip and its leaf are both above the rank cap of this path in the original ranks.

Here is why rebuilding still supplies the path lists. The pivot rank is below the old minimum, so it satisfies the same comparison against every admissible frame, even though the new tip need not meet the old rank cap. For i<r of rank H, a nonadjacent sender at a later position l≤r must have l>H by the choice of exit. If N counts charged predecessors inside the new base at a cut q<H, then

    N + min(r,H) + q ≤ c + H,
    N + r ≤ c + i + 1 + max(r−H,0).

These follow by counting earlier positions by rank or index and allowing the tip and the immediate follower. The first bound suffices for H≤r. For H>r every exit of rank in [1,q] lies on a fixed descending chain of r steps, since any other such exit could be used as a tip at a lower pivot. Hence their number E is zero or satisfies E+H≤q+r+1. If the list is deficient, write I,P as above. The second bound at cut zero gives |I|≤m, forcing q>0. The first gives |P|+q≤m+H−r. The strong certificate |P|+|I|+E≥2m+3 is impossible. The upper path uses the previous backward-arc bound. This justifies the alternative pivot.

In the absence of these arcs, the predecessors at cut q inside B' for target P(j), j≥9, are confined to

* P(h) with max(q−7,min(9,j−5))≤h<j−1 or j<h≤16,
* P(1) if q<9,
* w if j≥15 and q<8.

From 2|P|+q≥35, with P now the charged predecessors of the target, at least 1 external vertex remains for j=9,10, at least 2 for j=11 through 13 and at least 4 for j=14 through 16. In particular the other request has at least one option, the special request at shifted index 11 or 12 has at least two, and the source has at least four. Choose distinct vertices in that order. The booking at P(1) is separate. This also handles a repeated source.

## Checks and limits

Local Lean 4.33.1 proofs include Nine.eightSlots, Nine.guardedSlots, Nine.ruleOut, Nine.reserveTwo, Nine.slideTwo, Nine.mainCase, CompleteNine.combined, CompleteNine.embed, CompleteNine.embedDual and NineAudit.all24. All 31 new theorems in 13 modules were checked with only standard axioms in their dependencies. The two reference statements with placeholders are outside these dependencies. This page records the mathematical argument.

A separate finite audit matched all 24 profiles against AC and checked the 164 pairs (j,q) in the last count. Historical coverage is now 669 out of 675. The six left in that sample have a=6, n=2 and t=1. In those cases r>2n+4, so the tight tip lemma does not directly force the same fan. The historical sample is not exhaustive for F1.
