# Burr · L13.4 · AC · A smaller palette and a finite reduction

Partial result for [R1.H2](https://lefttosolve.com/p/opg-oriented-trees-in-n-chromatic-digraphs.R1.H2), continuing [AA](ForkBookings.md) and [AB](ForkReach.md). This leaves the full conjecture open.

Take a directed path x(c−1) → … → x(0) and add x(r) → w with c=r+a+1. Attach d distinct leaves directed into the base, including t leaves at w and n=d−t on the path. Attachments can repeat a target. The claimed copy is injective in a finite digraph with underlying chromatic number at least 2k−2, k=c+1+d. Global reversal is allowed.

In F1 there is an attachment at the source and t≥1. A path request at i has at least its price in strictly cheaper path requests. The prices are 1 below r, floor((a−1)/2) at r and floor((c−i)/2) above r.

## Main consequences

* For a≥5 and r≥7 a sufficient set of inequalities is 2a≤r+2, a≤2t+3 and 4a≤r+2t+4+2 floor((a−1)/2).
* For a=5 this covers every r≥10. At r=8 combine the new bound for t≥2 with AB. At r=9 only t=1 with exactly two path requests outside {9,10} and at least one in {9,10} needs more work.
* For r=7 or 8 and a≥5 the full F1 question reduces to **at most 398 attachment profiles** up to reindexing the leaves. Each has n=2. In particular a≥r+3 suffices for every t and t≥r+9 suffices for every a≥5. Host order is unbounded throughout.
* These 398 profiles are a separate list from the earlier experimental sample. In that sample AC certifies 44 more, bringing coverage to 645 out of 675. Of the 30 left, 24 have r=9, a=5, n=3, t=1 and six have a=6, n=2, t=1. None of the 398 is in that sample.

## Why the high vertices need only 2a colours

Work in the oriented reduction as in AA. Use the maximal rank construction, with the positive ranks through r frozen. A marked vertex of rank f>1 has a descending arc dropping one rank. Put h(x) equal to the maximum length, capped at a, of a path ending at x with ranks strictly increasing as one goes backwards from x. Vertices above r with h=a are deep. Assume the required fork with its increasing upper chain does not exist.

At a deep vertex x, the unit downward successor is unique. Any other outgoing neighbour above r must lie on **every** increasing chain of length a above x. Otherwise take that neighbour and the downward successor as the two exits. The earlier maximal-rank argument rules out equal ranks on adjacent high vertices and forces a path of unit steps between the endpoints of an upward arc. If x and a higher neighbour y are both deep, the unit predecessor map P satisfies P iterated f(y)−f(x) times on y equals x. For an upward arc this also follows by following the pinned chain to y. Every intermediate vertex is deep and consecutive ranks differ by one. In particular the gap is at most a.

Colour high vertices with h<a by h. Give the deep vertices $a$ ordinary colours and offer an extra colour, shared with h=a−1, to x only if an outgoing deep neighbour lies exactly a ranks higher. Such a jump forces every vertex on every length-a chain above x to be deep. A higher neighbour of height a−1 pointing into x would start an alternative chain. An outgoing higher neighbour of height a−1 would be pinned on a chain. The two lower-neighbour cases follow from growth of h and the forced walk. Thus the shared colour is safe.

To colour any finite subset of the deep vertices, first look at its least rank. If some vertex x there has an upward arc to a deep vertex of the subset, remove x. Among its higher neighbours in the subset there is at most one per rank. Outgoing ones are pinned. Any incoming one must be a unit step, and starting a chain through it and tracing the pinned neighbour down by P fixes that first step uniquely. So x has at most a−1 higher neighbours, or at most a if offered the extra colour. Extend the colouring by induction.

Otherwise remove the entire least rank b. All edges back to this layer from the remaining subset come from rank b+1. In the remaining colouring swap ordinary colours 0 and 1 on precisely those vertices whose P-ancestor at rank b+1 has colour 0. The endpoints of every remaining edge have the same ancestor at that level. This preserves the colouring and frees 0 for the removed layer. This proves the 2a bound.

## From colours to distinct leaves

Write m=c+d−1. At a positive vertex x the certificate is 2m+1≤2|I|+fee for some q≤r below its rank. I contains the predecessors of rank zero or greater than q. For q<r the fee is q. At q=r the low part is the minimum of r and the sum of the number of distinct low outgoing ranks and the number of low predecessors. The high part is bounded by 2a, the number of high exits and the earlier chain charge. The low ranks are frozen at this stage. Counting colours in the marked neighbourhood gives this fee, so the list-colouring contradiction still produces a fork.

Choose a minimum-rank lower exit at the fork and, down the path, a minimum feasible positive successor at each step. For i<r, if an earlier high vertex sends to x(i), all low outgoing ranks at x(i) are less than i. In the q=r case let D count earlier high senders, J the base vertices in I, O the high outdegree. Counting upper-path positions jointly gives O+J≤D+2+(r−i)+a. The number of all internal predecessors is at most (i−1)₊+a+2. Combine this with the identity |I| plus the low indegree equals the full indegree. If D is empty use O≤a as well. At q<r use the ordinary rank split. This proves the following loss test.

For each request choose an integer loss l≥0. It has at least d−l available external predecessors if its corresponding inequalities hold. Put b=max(i−1,0), and e=0 at i=r and 1 above it.

| Target | Sufficient conditions |
|---|---|
| w | 2a≤r+2l |
| i<r | b+min(b,a−1)+2≤r+2l and min(a,r−i)+2≤r+2l |
| i≥r | r+a+2e≤i+4+2l and r+4a+2e≤2i+4+2l |

It suffices that each loss is at most the number of strictly smaller losses. Indeed, for a nonempty subfamily take a request of smallest loss in it. All cheaper requests lie outside it, and this one list alone is at least as large as the subfamily. Hall now gives an injection. Under the first set of inequalities above, use 0 at the source, 1 at w and price+t elsewhere. For r=9, a=5, t=1, charge 0 and 1 to a designated source and tip request, 4 to requests at 9 or 10, 3 at 11 and 2 elsewhere. The only possible failure is the stated bottleneck.

## Bound on the displacement for two path requests

For r=7,8 use the AB alternative. The hard case provides a long sequence P with f(P(j)) positive, strictly increasing and at most r−1+j, and P(j+1) → P(j). All positions 1 through c−1 send to w. The initial base has at least t−1 external senders to w. Set M=2t+2−r. Assume t≥r+3 and either a≥7 or 2t≥c+10+r.

A shift s in [1,M] is eligible when P(r+s) sends to w. Take positions s through s+c, including the leaf at the source. There is always a predecessor of P(s+i) outside these positions and w, where i is the second path request. Indeed the certificate with m=c+t, under failure, first forces q≥r, excluding w. At most c positions remain. Their distinct ranks lie in (q,r−1+s+c] and omit the target rank. Hence twice the number of counted predecessors plus q is at most 2c+r+s−2≤2m, a contradiction.

It remains to leave t+1 senders to w outside the shifted positions, so the second leaf can be removed without conflict. This holds if at least four positions in the window fail to send to w, or if the prefix 1 through s−1 already contains at least t+1 senders. If both tests always fail, every eligible window has at most three misses. Starting at shift 1, there is then an eligible shift in the last four positions up to every cutoff ≤M. Thus every block of nine starting at k in [1,M] has at most three misses, by going back at most three shifts. Write G(s) for the misses in positions 1 through s−1. It vanishes through s=c. Cutting off blocks of nine gives 2G(s)≤s−c+3 for s≥c, improved to 2G(s)≤s−c for s≥c+9. An eligible s≥M−3 now has at least t+1 prefix senders. This contradiction proves the shift claim.

## Precise residual and validation

Combine this argument with AA for n≥3, the single-request lemma and the small shifts of AB. For r=7,8 and a≥5 the residual has n=2, 5≤a≤r+2, 1≤t≤r+8, and i below r or among the last three path positions. More precisely discard a tuple in this range whenever any of the following applies.

* (r,a)=(8,5), t+3≤a, or r≤a and t<a.
* t≥r+3 and either a≥7 or 2t≥2r+a+11.
* t<a and at least one of i≥r, r+2t≤2a+1, or the conjunction of t≥2, r+t≤2a+1 and r+t<2a+i.
* 2a≤r+4, i<r and the lower loss test holds at l=0.

The following counts refer to **remaining parameter choices**, each still allowing arbitrary hosts.

| r | a=5 | 6 | 7 | 8 | 9 | 10 | Total |
|---|---:|---:|---:|---:|---:|---:|---:|
| 7 | 60 | 101 | 30 | 20 | 10 | 0 | 221 |
| 8 | 0 | 66 | 45 | 33 | 22 | 11 | 177 |

Lean 4.33.1 checked 66 declarations in 21 new modules. The key declarations in BurrP1.Twin.Spine are Tariff.palette, Tariff.lower, Tariff.many, Tariff.nine, Window.slide, Window.pair, Window.embed, Window.embedDual, Window.reduce78, Window.boxed and Window.tally. The latter computes the length of the explicit residual list in the kernel. A separate enumeration matches every tuple. The public note gives the argument. None of the checked declarations depends on sorryAx or a project-specific axiom.
