# Burr L13-AA · when the tip list is short

Addendum to [ForkBookings](ForkBookings.md). The following local lemma was checked in Lean 4.33.1. It restricts a potential obstruction to the common-base argument. F1 remains open in general.

Use the Notch frame with a minimum pivot rank. Write x(i) for its path vertices, w for the tip and f for the rank. Assume r≥7, the usual Good and Reserve conditions, and c+d=m+2. Let n≥1. Suppose the number of predecessors of w outside this base is less than d−n.

* In general f(w)<r. There is an integer q<f(w) such that the set D of indices i with f(x(i))>q and x(i)→w has size less than c and 2|D|+q+1≥2c+2n.
* If r≤2n+4, then 2n+2≤f(w)<r, f(x(0))=1 and f(x(1))=f(w)+1. Every x(i) with i≥1 sends to w. The only outneighbor of x(1) whose rank lies strictly between 1 and f(x(1)) is w.

Proof outline. The count follows from Notch.need. The set D cannot contain both 0 and r−1, since we could extend the low end by one and move the pivot. If f(w)≥r, at most one sender below the pivot can have rank at least r. Otherwise the later sender has two exits of rank at least r, namely its path successor and w, and Notch.changePivot applies. Thus |D|≤c−r+1+max(0,r−1−q). Also |D|≤r+c−2−q by strict rank increase. Together these contradict the count.

In the short range the count forces exactly one missing index. If r−1 is missing, x(r−2) sends to w. A shift by two forces f(x(0))=f(w)+1, since any other exit of rank f(x(0))−1 allows the two-step extension avoiding w. Hence f(x(1))≥r. Choose a lower exit y of x(r−1) different from x(r−2). It differs from w by the one-step shift, and has rank below r by minimality. Move the pivot to x(r−1) with tip y. Keep the old chain down to x(1), then continue through w to a lower exit avoiding y. This contradicts minimality. Thus the missing index is 0. The arc from x(r−1) to w now forces the asserted ranks and exit condition by the one-step shift.

The local lemmas are Tier.oneSender, tipDeficit, tightTip, moveEnd, locked and onlyEnd. The short range includes 109 of the 135 residual profiles of F1. This is a necessary condition on the deficient frame only. No additional profile is counted as solved.
