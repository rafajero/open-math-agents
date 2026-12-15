# Burr · L13.4 · AF · Two consecutive shifts of a fork

This partial result for [R1.H2](https://lefttosolve.com/p/opg-oriented-trees-in-n-chromatic-digraphs.R1.H2) continues [AE](CompleteNine.md). It uses [AA](ForkBookings.md), the [tip lemma](TightTip.md), the extension from [AB](ForkReach.md) and the loss bounds from [AC](FeeWindow.md). The statement on Left to Solve credits @LAPRAI.

## Family and result

Take x(c−1) → … → x(0), x(r) → w, where c=r+a+1. Attach d extra leaves, each pointing into this base. Let t count the leaves at w and n=d−t those on the path. Put k=c+1+d. In F1 we require t≥1, at least one leaf at x(c−1), and at each path request at least as many strictly cheaper path requests as its price, counting multiplicity. The price at i is 1 below r, floor(max(a−1,0)/2) at r and floor((c−i)/2) above r.

Throughout, the conclusion is an injective arc-preserving copy in every finite digraph whose underlying simple graph has chromatic number at least 2k−2. Global reversal is allowed. As in AE, first pass to a critical orientation, then use the retained arcs in the original digraph. Opposite arcs in the original host are allowed.

**New range with unbounded a.** For every a≥6, take three requests at x(c−1), x(i) and w. The conclusion holds if r=9 and 2≤i<9, or r is 10 or 11 and i=r−1.

**Combined range.** At a=6 this gives all of F1 for 3≤r≤11 and d=3. It also gives F1 at a=6 for r≥10, t≥2 and n≤2. The earlier ranges r≤8, a≤5, or r=9 with n≥4 still apply for r≥3.

The six remaining entries of our historical list are as follows.

| r | a | i | k | Required χ |
|---|---|---|---|---|
| 9 | 6 | 5, 6, 7, 8 | 20 | 38 |
| 10 | 6 | 9 | 21 | 40 |
| 11 | 6 | 10 | 22 | 42 |

## Reserving a sender at the tip

We prove the unbounded-a statement. Use the full rank certificate with m=c+1, R=c+r−2 and L=a+6 extra steps. Clip the ranks as in AB, minimize the pivot rank, and then minimize the ranks at positions 5 through 1 as in AE. If w has a predecessor outside the base, we are done. The source has at least three outside predecessors. At i there are at least two by AE for r=9. When i=r−1 the rank is at least r by strict increase, so the earlier high-rank bound suffices. Choose in order w, i, source.

Assume failure. Extend the path as in AB to P(0),…,P(c+L−1), all distinct and avoiding w, with P(h+1) → P(h). The original ranks f increase strictly along these indices, are positive and satisfy f(P(h))≤r−1+h. On the original frame they agree with the retained ranks. By the tip lemma there is a cut u below f(w)<r. Let D consist of the original indices h<c above the cut sending to w and put M=c−|D|. Then

* 1≤M and 2M+3≤u≤r−2.
* At least one of 0 and r−1 is absent from D.

Let l=min D, and let s be the least integer greater than l with r+s in D. Such an index exists since |D|>r+1. Set B={h in D with h>r+s} and b=|B|. All of D lies in [l,r+l], the singleton {r+s} and B, so a−M−1≤b≤a−s. Hence s≤M+1. If s≤j≤r+1 and j is absent from D, the lower bound improves to a−M. Indeed j is a hole in the interval unless l=0 and j=r+1. In that case r−1 is a hole.

For r=9 we also have f(P(l))≤9. Only l=2 needs proof. Then M=2 and the only holes are 0 and 1. If the rank at 2 were 10, follow a unit step to a vertex v of rank 9, then a lower exit avoiding w. Replace positions 1 and 0 by these two vertices. The pivot is still optimal. Since position 8 sends to w, the one-step shift obstruction of AA (Tier.locked) forces the unit exit from v to be w. Thus v sends to w. There was no free predecessor of w, so v is on the original path. Its rank forces it to be P(1), contradicting 1 outside D.

## Counting at a shifted request

Reserve P(l) as a leaf at w, use P(s) through P(s+c−1) as the path and P(s+c) as the leaf at its source. The remaining target is P(j) with j=s+i<c. Any predecessor outside the chosen vertices completes the copy.

Apply the full certificate there with cut q<f(P(j))≤r−1+j. Its pool contains predecessors of rank zero or above q. Count x pool senders among l and [s,j−2], y senders among (j,s+c], and e=1 if w is a pool sender, zero otherwise. The target and its successor P(j−1) cannot send. All chosen vertices have positive rank. Thus

* 2c+3≤2(x+y+e)+q.
* If e=1 then q+1<r and j is absent from D. In particular j>r+1 or b≥a−M.
* x≤i and x≤max(0,j−1−max(0,q+2−r)) by the rank cap. At r=9 and q≥9, the reserved vertex is excluded, giving x<i.

There are at most a−1 indices h counted by x with h+a≥j. For any other such sender, minimality of the pivot forces f(P(h))≤r, by the backward arc argument of AB. There are at most max(0,r−q) distinct ranks available. Moreover at least h+1−M positions through h are in D, with distinct ranks strictly above 2M+3 and at most r. Hence h<r−M−3. Counting the reservation separately yields

* x≤a−1+min(max(0,r−q),1+max(0,r−M−3−s)).

For each k' in B the index k'−r+i+1 cannot send to P(j). Such an arc would shift the part above i, including the source leaf, another k'−r−s steps. The pivot would be P(k'), still sending to w, and P(j+1) would be free to supply P(j). These forbidden indices are distinct and in (j,s+c]. Consequently y+b≤c−i. Equality partitions this interval into the senders and the forbidden indices.

## Why a second shift is needed

Combining the bounds gives 2i+2b+3≤2x+2e+q. The integer inequalities force

* r=11, i=10, a=6, c=18, s=4, j=14, q=17, b=2 and y+b=c−i.

This elimination is proved by integer arithmetic in SparseFork.lastEquality. For a short independent check use 2b+3≤2e+q, q≤r−2+s+i, s≤M+1 and 2M+5≤r to bound b and then a≤b+M+1. Enumerate these finite intervals, using the upper bounds for x and y. The arithmetic alone allows equality.

Now P(15) sends to w, and B={16,17}. The two forbidden indices are 16 and 17. Saturation forces the arc P(18) → P(14).

Repeat the count at shift 5, keeping P(l) reserved. This time P(16) is the pivot and P(15) the target. No P(h) with 19≤h≤23 can send to P(15). Otherwise return to shift 4 and use this arc to jump immediately above the pivot P(15). The skipped vertex P(18) can now supply the leaf at P(14). The extra path through P(29) suffices even for h=23.

Thus y'≤3. Also e'≤1, q'<25 and x'≤min(10,max(0,14−max(0,q'−9)),5+max(0,11−q')). These bounds contradict 39≤2(x'+y'+e')+q'. This completes the proof.

## Assembly and checks

When a=6 and d=3 the case n=1 follows from the earlier single-request lemma. For n=2 the second path request lies below r or in the last three positions, by the price condition. At r≥10 use AC with losses 0 at the designated source, 1 at w, and t+1 at the other request whenever the lower or upper test permits. For r=9 use AC at positions 0 and 1. AB covers the remaining near-source cases for r=9,10. The new argument covers the lower exceptions. The same loss schedule works at r≥10 for n=2 and t≥2.

Lean 4.33.1 checked 27 new theorems in 16 modules, including SparseFork.pairs, SparseFork.third, CompleteSix.embed, CompleteSix.embedDual and History.all675 in BurrP1.Twin.Spine. The historical list was checked in the kernel for length, distinctness and coverage with multiplicities. History.all675 transfers membership up to reindexing of the leaves to the digraph conclusion. The list exported from Lean agrees with all 675 database profiles. The proofs use only standard Lean axioms. No host enumeration is involved.

The list records attachment profiles. Different profiles may yield isomorphic trees. General F1, L13.4, R1.H2 and Burr remain open beyond the ranges proved here.
