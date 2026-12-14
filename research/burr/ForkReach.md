# Burr, L13.4, AB — extending and moving a fork

This is a partial result for [R1.H2](https://lefttosolve.com/p/opg-oriented-trees-in-n-chromatic-digraphs.R1.H2), continuing [AA](ForkBookings.md) and [the tight tip lemma](TightTip.md).

Use a directed path x(c−1) → … → x(0) with the extra arc x(r) → w. Write c=r+a+1. Add d distinct leaves directed into these c+1 vertices, giving k=c+1+d. Write t for the number at w. The target host is a finite digraph whose underlying simple graph has chromatic number at least 2k−2. All statements also hold with global reversal.

## Results

In F1 the source receives a request, t>0, and every path request has at least its price in strictly cheaper path requests, with multiplicity. At i<r the price is 1, at r it is floor((a−1)/2), and at i>r it is floor((c−i)/2).

* For r in {7,8}, a≥5 and 1≤t≤a−3, the embedding exists throughout F1, for any number of path requests. This is ForkBand.band together with the graph transfer in ForkBand.embed and ForkBand.embedDual.
* With exactly two path requests, at c−1 and i, a≥5, t≥1, we prove the following sufficient conditions directly, including repeated requests at the source.
  * For r in {7,8}, i<r, it suffices that r+2t≤2a+1. A second sufficient condition is 2≤t≤a−1, r+t≤2a+1 and r+t<2a+i.
  * For r in {7,8} and c−3≤i≤c−1, it suffices that t≤a−1.
  * For r in {9,10} and c−3≤i≤c−1, t=1 suffices.

The finite triage gains 61 profiles beyond Z and AA. It now covers 601 of the 675 F1 profiles in that dataset. The 74 remaining profiles include 54 with three path requests. These counts do not bound the set of open cases of the conjecture.

## Proof outline

Use the oriented critical reduction. With two path requests put m=c+t and R=c+r−2. Use the full rank certificate at height R+L with L≤a+1+2d. Retain a rank f(x) only if some incoming path of length L starting at x has strictly increasing ranks bounded above at step h by R+h. Otherwise assign rank zero. Every lower-ranked out-neighbour of a retained vertex satisfies this condition by prepending one vertex and dropping the last one. Thus all required descents persist. At a threshold q, positive low incoming neighbours that lose their rank move into the pool counted twice, and all low outgoing ranks relevant at a retained vertex are unchanged. This preserves the full certificate. A consecutive descending chain from the high vertex shows that rank R survives. Choose the old minimal frame for the modified ranks, then extend the source using the retained path. Use the original ranks for counting on the extension.

For r=7,8 the original frame suffices if w has t free predecessors. Otherwise the earlier tight tip lemma gives P(h) → w for 1≤h<c. Shift by s=t+1. Use P(1),…,P(t) for w and the path from P(s) through P(s+c−1), with P(s+c) paying for the source. For the remaining request at j=s+i, an outside predecessor suffices. A chord P(j+1+B) → P(j) allows the part above i, including the source leaf, to move by B more places and releases P(j+1).

For i<r allow 1≤B≤a−s. Without either option, the incoming pool at threshold q is confined to the indices in [max(1,q+2−r),j−2], the single follower j+1, and [i+a+2,s+c]. The certificate 2m+1≤2|pool predecessors|+q rules this out if r+2t≤2a+1. At the boundary exploit the t−1 original external predecessors of w. If one lies outside the entire window, it can replace any one of the early bookings. Otherwise each such predecessor at index h in [c,s+c] gives one further forbidden chord index i+1+h−r, since the pivot could move to h. Counting these distinct indices gives the second lower-arm condition.

For i≥c−3 a jump after i leaves the pivot fixed. If there is no usable jump or outside vertex, the rank count forces an earlier sender P(n) → P(j) with n<r and rank above r. Use P(n) as pivot and P(j) as the new tip. Trace a descending chain below the pivot and keep P(n) through P(n+a) above it. Any forbidden long backward arc of high rank would give a frame with strictly smaller pivot than the original optimum. This yields both path reservations on the new base. Choosing the earliest charged high sender bounds the charged predecessors in the lower segment, so at least t remain free at the new tip. For r=9,10 and t=1 the old deficit allows up to two missing positions. One must be 0 or r−1, leaving a choice of shifts 2 and 3. The rank count controls the early low senders. After changing the pivot, P(j+1) itself pays for the new tip.

For arbitrary path multiplicity in the stated band, use Trail.single for one and Tier.narrow for at least three. The price condition for two forces i<r or i≥c−3. Combine the preceding conditions with Ascent.fit at the small endpoint.

## Verification and limitations

Lean 4.33.1, 41 checked declarations including the arithmetic sweep. Axiom reports contain at most propext, Classical.choice and Quot.sound. The two reference statements with placeholders are outside the proof dependencies. The profile sweep checks numerical hypotheses, with the mapping from the historical dataset checked separately. This note describes the local formalization. The general F1 claim, L13.4, R1.H2 and Burr remain open here. In particular, a shift that pays for two path requests need not leave a third predecessor free.
