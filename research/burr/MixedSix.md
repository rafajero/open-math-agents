# Burr L13.4 AM–AN — mixed targets and a fixed leaf

Partial progress for [R1.H2](https://lefttosolve.com/p/opg-oriented-trees-in-n-chromatic-digraphs.R1.H2), formal statement by @LAPRAI. Extends [AL](FreeSix.md). Neither the step nor the full conjecture is claimed.

Use x(c−1) → … → x(0) with x(r) → w and c=r+a+1. Add d leaves directed towards this base, k=c+1+d. A finite host digraph of underlying chromatic number at least 2k−2 contains the following shapes and their global reversals. Extra arcs, including opposite arcs, are allowed.

Here F1 means Tier.First. At least one request is at x(c−1) and one at w. Charge a path request at j the price 1 for j<r, floor((c−r−2)/2) at r and floor((c−j)/2) above r. Each path request of price h requires at least h path requests of strictly smaller price. Multiplicities count.

* AM: a=6, r≥14, F1. For r≥16 the stronger AL result still dispenses with the price ordering.
* AN: a=6, r≥12, F1, provided there is no request at r or at least four requests outside {r,r+1}, including those at w.
* AN also covers any a≥1 and r≥7 in F1 if every path request has index at least r−1 and there are at least floor((r−1)/2) path requests. This uses the previous Tier.simultaneous: strict positive ranks along the path imply rank ≥r at those indices. Thus the path lists pay the stated prices, and a set of requests containing a path request satisfies Hall by choosing one of least price in that set. For sets of tip requests alone the bound at the tip suffices.

## AM

Write i=r−1, R=r, K=r+1, C=r+2. Loss n means at least d−n available predecessors on a common frame. The two distinguished requests cost zero. For r≥14 the previous Tariff inequalities give loss at most three everywhere and two except at i,R,K. If there is any third cheap request, use AL. Otherwise, unless there are only the two designated requests, the price condition forces i to occur among the remaining requests.

If i has d−2 choices use losses 0,0,2,3,… . Otherwise the AL saturation forces p(K)→p(i) and rank of p(i) above r. In the upper estimate at K, insert i into the index set of potential lower predecessors. It satisfies both numerical restrictions but cannot actually send an arc into p(K). This improves the loss by one, so if K occurs it supplies the third cheap request. Without K, use the AL shift with new tip Z of rank 1 and new bottom U of rank 7. The old source is reserved as a leaf. The targets i,R are now p(r−2),p(i). Both have d−2 choices outside the old path and {U,Z}, the second because p(i) and p(r−2) are excluded from its internal predecessors and neither U nor Z belongs to the cut-seven pool. Z has d−1 choices. Hall with the fixed leaf finishes.

## AN

Now losses are at most four, at most three outside R,K and at most two outside i,R,K,C. For d≤3 use the previous small cases. With d≥4 we have at least four requests outside R,K: if R does not occur and K occurs, its price three forces three cheaper path requests, in addition to the tip. Choose a third cheap request if available and a fourth outside R,K. Losses 0,1,2,3,4,… suffice.

Otherwise the remaining requests are in i,R,K,C, including i by minimal price, and a fourth request can be chosen at i or C. Use the same ordered losses on the original frame if i has d−2 choices. If not, shift as in AM. The new K,C targets are the old R,K. In the upper count, the old tip is free and the only additional forbidden vertices are U,Z. At cut t their contribution is zero at t=r, at most one for 0<t<r, at most two at t=0. At t=r there are at most eleven internal predecessors at R and ten at K. This gives losses four and three respectively. The shifted i and R still cost two, and the fixed representative argument extends to the five loss levels.

For a=6 and r=12,13, failure of the new count condition within F1 forces a request at R and exactly three requests outside R,K: the tip and two path requests of price below two. This necessary condition is not a counterexample and can overlap other sufficient criteria.

Lean 4.33.1, local reduced statement imports. Main declarations in BurrP1.Twin.Spine are Middle.embed and Last.embed and their duals. See also Last.obstruction, Tier.late, Reach.matchOneFixed and TightStage.shiftUpper.