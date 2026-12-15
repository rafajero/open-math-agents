# Burr · L13.4 · AG and AH · A movable fork and repeated leaves

Partial result for [R1.H2](https://lefttosolve.com/p/opg-oriented-trees-in-n-chromatic-digraphs.R1.H2). The official statement credits @LAPRAI. The argument builds on our earlier [fork construction](ForkBookings.md), [rank and extension lemmas](ForkReach.md), [loss tests](FeeWindow.md) and [two shifts](CompleteSix.md).

## Statements

Let c=r+a+1. Take x(c−1) → … → x(0) and x(r) → w. Attach d more leaves pointing to specified positions of the path. Put k=c+1+d. In each case below, every finite digraph of underlying chromatic number at least 2k−2 contains an injective copy. Extra arcs and opposite arcs in the host are allowed. The conclusion holds also after reversing all tree arcs.

1. **Repeated target.** Assume r≥4. Designate a leaf at x(c−1) and at least one at x(i), where r<i, i+2≤c and i+(i−r)≤c. All other leaves can point to x(i) or to arbitrary positions strictly below r. Multiplicities are unrestricted.
2. **Two upper targets.** For r≥9 and a=6, the three requests at x(r+6), x(r+1), x(j) are covered for every r+4≤j≤r+6, including j=r+6.

In our F2 sample the prefix deferred by the price rule leaves one distinct path target and no request at w. AG certifies nine instances of the earlier loss tests. AH proves the first statement for 115 profiles including those nine, and the second for the remaining nine. This exhausts the historical list of 124 profiles. F2 with arbitrary parameters and the full conjecture remain open.

## The common list condition

For d finite lists on the same copy, suppose n distinct designated lists have sizes at least d−j in order j=0,…,n−1, and every other list has size at least d−n. Hall gives distinct representatives. Indeed in any nonempty subfamily the least loss has at least that many cheaper lists outside the subfamily. Its list alone is large enough. This is Solo.assign via Ascent.matchLists. Charging the residual target loss n works at every multiplicity if its list has the required size. The separate arithmetic premise of Ascent.missing holds in 122 of 124 profiles. That lemma constrains exits under a deficit and does not supply the representatives.

## Proof of the first statement

Work inside a critical orientation as in Relay.critical. Incorporate the designated source leaf into the path. Write C=c+1 for the new path order, l=d−1 for the number of remaining leaves, A=C−r−1, b=C−i−1 and δ=i−r. Thus 1≤δ≤b and b≥2. It suffices to have l free predecessors at i and l−1 at each lower request. The list lemma with one distinguished request at i applies.

Use Wide.longFork with m=C+l−2 and a path of N=C+b+2l positions. Its required height N+r−1 equals 2m+2−δ. Recall the rank certificate used here. At a positive-rank vertex there is a cut q below its rank with twice the number of predecessors of rank zero or above q, plus q, at least 2m+1. A positive vertex of rank greater than one has a unit descending exit.

Take a path P with positive strictly increasing ranks f(P(h))≤r+h and P(h+1) → P(h). Below r impose the shortcut condition of Descent.initial. A shortcut from j to h with h+1<j<r and f(P(h))≤r requires f(P(h))<j. Minimize the pivot rank subject to one of two alternatives.

* There is a spare exit w from the pivot outside the entire path.
* The pivot has more than C+l outgoing neighbours. Choose w after selecting the C positions and l leaves.

Descent.initial ensures existence. If h<r and f(P(h))>r then P(h) has outdegree at most C+l. Otherwise rebuild at h, keeping the upper path translated and descending afresh below the new pivot. Choose the least feasible exit rank successively after a unit step. This keeps the shortcut condition. The second alternative would contradict minimality. The same argument works below a rebuilt pivot of no higher rank.

**Two ways to supply i.** If P(h) sends to P(i) with h+A<i and f(P(h))>r, rebuild at h with tip P(i). It misses the first C positions. The new target is P(h+δ), still below the original pivot because δ≤b. Its outdegree is at most C+l by the preceding observation. Its degree is at least 2(C+1+l)−3. At most C−1 predecessors are internal since neither the target nor its successor can send. This leaves at least l external predecessors.

Otherwise the prefix estimate Flex.oneInterior, localized from Arm.interior, gives at least (2l+b+1)/2 predecessors outside the prefix through i. Indeed twice their number plus r+i+A is at least 2m+3 by the rank cut, strict increase, and the absence of high senders at distance greater than A. Reserving a fixed tip costs at most one predecessor. Thus twice the remaining number plus b+1 is at least 2(b+l). Apply Jump.choose with cost b+1 to the next 2b+2l positions. Its window condition holds since twice floor((b+1)/2)≤b+1. It selects b consecutive positions starting at a sender to i and leaves at least l senders outside the path and any fixed tip. In the large-outdegree alternative choose the tip now, avoiding the selected leaves.

For each lower target of rank above r use the same degree bound. At rank at most r, Descent.count bounds twice the internal senders above the cut plus the cut by 2C. Subtract from the certificate to get at least l−1 external predecessors. The jump preserves the lower prefix. On a rebuilt path the shortcut condition still holds. This proves the simultaneous bounds. Undo the promotion by Reserve.reindex and permute the leaves back.

## Proof of the second statement

Here C=r+8 after promotion, l=2, m=C, i=r+1, j=r+α with 4≤α≤6. Take N=r+13 and the same minimum flexible pivot with outdegree threshold C+2. Put e=0 if its outdegree exceeds the threshold and e=1 otherwise. In the latter case fix the outside tip.

If some high vertex P(h) of rank above r sends to P(k') with h+6<k' and h+1<r+e, switch the pivot to h, now requiring the tip to avoid only the first c=C−1 positions. Use P(k') as tip. The new vertex at i is P(h+1) of outdegree at most C+2, including the boundary h+1=r when e=1. Minimize the pivot rank again among such paths strictly improving the original pivot rank and retaining this outdegree bound at i. An earlier high sender at distance greater than six into the first c positions would allow another switch. In that switch the current pivot also has outdegree at most C+2, since otherwise it would improve the original flexible optimum. Thus the prefix and outside estimates of Arm give at least three slots at the original source and two at j. The degree estimate gives three at i. Apply Solo.assign.

In the absence of that switch, take a shift t among 2,3,4,5 with P(r+2+t) sending to P(i), if possible. Shift everything above i by t and reserve P(r+2) as its leaf. Otherwise take t=0. In this last case the prefix bound leaves at least five senders to i outside the prefix and any fixed tip. Only the first two later positions may send, leaving at least three free.

At K=r+α+t the later path occupies 7−α positions. For the rank cut q there, let D count senders above q at indices u≤K−2 satisfying u≤r+2 or u≥r+2+t. Include the reservation when t>0. Write p=1 if t>0 and zero otherwise. With truncated subtraction indicated by a positive part, the four bounds are

* D≤r+α−1+p by counting positions.
* D≤(r−q)₊+max(5−t,α−e)+p by excluding the high senders that would permit a switch.
* D≤(2r+2−q)₊+α−3 by separating indices through r+2.
* D≤(2r+α+t−2−q)₊ by strict increase and the rank cap.

With q<2r+α+t these imply 2(D+e+7−α)+q≤2C. The certificate requires at least 2C+1, so there is a sender outside the used positions, reservation and fixed tip. For t=0 choose a distinct leaf at i afterwards. In the other case its leaf was reserved. Select the tip last if e=0. The vertex in position C−1 supplies the original source leaf.

## Verification

Lean 4.33.1 checked 51 theorems in 18 modules. In BurrP1.Twin.Spine the central results are Solo.assign, Flex.fit, Flex.fitSource, Flex.last, FlexAudit.embed, FlexAudit.embedDual and FlexAudit.all124. The kernel checked the list lengths, disjointness and residual predicates. A separate export matched all attachment multisets to the historical data. Only standard Lean axioms occur in the checked dependencies. These are statements for arbitrary finite hosts, with no claim that profiles are pairwise nonisomorphic.
