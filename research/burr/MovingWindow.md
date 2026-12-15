# Burr · L13.4 · Moving windows on a fork

Partial results for [R1.H2](https://lefttosolve.com/p/opg-oriented-trees-in-n-chromatic-digraphs.R1.H2). The formal statement credits @LAPRAI. We use our [previous flexible pivot](FlexFork.md) and [earlier bounds for a tip](CompleteSix.md). All host conclusions below concern an arbitrary finite digraph with underlying chromatic number at least 2k−2. The copy is injective, may have extra arcs, and the host may have opposite arcs. Global reversal of the tree is included.

## AI and AJ · One repeated target

Write c=r+a+1. Add x(r) → w to x(c−1) → … → x(0). There are d additional leaves, each pointing to the path, and k=c+1+d. Take r≥4, r<i, b=c−i≥2. Designate one leaf at x(c−1) and one at x(i). Every remaining leaf may point to i or to any position strictly below r.

Put Δ=i−r, ℓ=d−1, κ=max(b+1,min(Δ,r)), z=⌊κ/2⌋, y=b−z. Any of the following conditions suffices.

* 2z≤b+1.
* ℓ+z≤b.
* y>0 and there is an integer n≥0 with ℓ≤ny and n(b−1)≤Δ+b+2ℓ.

This includes Δ≤b+1 (AI), extending Δ≤b in AH. In particular r≤b+1 suffices for unrestricted Δ and ℓ. When ℓ≤3, it suffices that min(Δ,r)<2b. Indeed if the first condition fails then Δ>b+1. For y≥2 take n=2. For y=1 we have Δ≥2b−2 and n=3 works.

### Adjusting the pivot and the reserve

In a critical orientation incorporate the designated source leaf into the path. Its new length in vertices is C=c+1. Use the same rank certificate as in AH, with m=C+ℓ−2, arm A=Δ+b and a path of N=i+1+2b+2ℓ+Δ positions. Then N+r−1=2m+2. Minimize the pivot rank with a protected tip or enough outgoing neighbours to choose the tip last.

If the pivot outdegree is at most C+ℓ, reserve its tip in W and put L=Δ+κ−1. Otherwise take W empty and L=Δ+κ+1. Suppose P(h) sends to P(i), has rank above r and h+L<i. Since the rank at position zero is at most r, h≥1. If Δ>r the inequality is impossible. Otherwise h+Δ≤r in the first case and h+Δ<r in the second. Also h+A<i. Switch the pivot to h, using P(i) as tip, and rebuild below h as in AH. The new target is P(h+Δ). Its outdegree is at most C+ℓ, by minimality in the strict case and by the degree split in the equality case. Critical degree gives ℓ available predecessors there.

Otherwise the prefix bound Flex.oneInterior gives, before reserving W, at least (2m+3−r−i−L)/2 predecessors outside the prefix through i. Since L+2|W|≤Δ+κ+1, at least b+ℓ−z are still available. The next b+T positions, T=Δ+b+2ℓ, form a sequence beginning with a sender to P(i). Choose a block of b consecutive positions starting at a sender. The first two numerical tests allow the original Jump.choose. The third uses the following general lemma.

### Repeated jumps

Start at index zero. If a block contains at most y senders, it spends at most y of the b+ℓ−z available predecessors. Otherwise move the start to its last sender. This advances at most b−1 places while leaving at least y senders strictly behind the new start. After n moves at least ny≥ℓ senders have been saved if no sparse block has occurred. The final block fits since n(b−1)≤T. This proves Jump.repeated and its application in Jump.choosePlus.

The jump preserves the lower prefix. The rebuilt path in the switch case has the same lower shortcut property. The lower estimate from AH therefore gives ℓ−1 available predecessors at each lower request in either case. Apply Solo.assign and undo the source promotion. For the high-degree alternative, select the tip avoiding the requisite slots at i before applying the lower estimate.

### Scope and checks

Flex.extendBoundary proves inclusion of AI in AJ. Flex.embedExtended and Flex.embedExtendedDual transfer the result to digraphs. A separate finite comparison uses one source leaf and ℓ leaves at i with r=4,…,20, b=4,…,9, Δ=1,…,18 and ℓ in {1,2,3,5,10}. Among these 9,180 parameter tuples, 3,315 pass the first criterion of AH, 510 more pass AI, and 3,396 more pass AJ (2,285 by the original window and 1,111 by iteration). The remaining 1,959 fail these tests. These counts compare just these sufficient conditions. They do not count nonisomorphic trees or establish that other methods fail.

## AK · The six-edge upper arm in F1 with three leaves

Take c=r+7, r≥3 and d=3. In F1, at least one leaf points to the source x(c−1) and at least one to w. Each path request must have at least its price in strictly cheaper path requests, counted with multiplicity. Prices are 1 below the pivot, 2 at the pivot and floor((c−j)/2) at j>r. The conclusion holds throughout this family. The only case still needed after AF is r≥12 with the three requests at x(c−1), w and x(r−1). In particular this is an unbounded extension in r.

### The low-rank charge

Set m=c+2. Use the [AC construction](FeeWindow.md) with one change in the rank certificate. For every positive-rank vertex v there is a cut t≤r below its rank. Write I for the predecessors of v of rank zero or above t. Then 2|I| plus the charge is at least 2m+1. At t=r keep the AC charge. For t<r use the smaller of t and the sum of

* the number of distinct ranks among the outgoing neighbours of v of ranks 1 through t,
* the number of predecessors of v of ranks 1 through t.

The low sets and their ranks are frozen during the rank increases that preserve a cut. Use the same smaller charge in the upper bound for unranked vertices at low cuts. In the colouring argument, if the highest rank of a positive outgoing neighbour is t<r, each distinct outgoing rank forbids one colour and each low predecessor forbids at most one. There are at most t such colours in all. This proves the modified estimate for the excluded colours. The terminal cut and the colouring of the higher ranks are unchanged. See TightStage.branch, with TightRank and TightPalette for the intermediate steps.

### Saturation

Take the resulting increasing-rank path p and tip w chosen as in AC, and write i=r−1. If p(i) has a predecessor outside the path and tip, use it. The bounds at the source and w each give at least three free predecessors. Otherwise all predecessors of p(i) lie on the base.

Let J be the number of its pool predecessors there, D the number at indices below i. The path and the long backward arc bound give D≤min(r−2,r−t+5), J≤D+8. At t=r, let O count outgoing neighbours of rank greater than r. The overlap estimate gives J+O≤D+9. Thus 2J+O≤27, while the charge is at most r+O. This contradicts 2m+1=2r+19 for r≥12.

For t<r we need 2J+t≥2r+19. The two bounds on D force t=7 and J=c−1. Every base vertex except p(i) and p(i−1) sends to p(i) and has rank above seven. In particular 7<f(p(0))≤r. No predecessor of p(i) has rank in 1 through 7. The smaller charge must equal seven, so p(i) has an exit z of rank one.

### Shifting by one

Take a unit descending exit u of p(0). It has rank between 7 and r−1. Use the new path u,p(0),…,p(c−2) in order of increasing index. Its pivot is p(i), its tip is z and its source leaf is p(c−1). The old tip w is now free.

The other path request is at p(j), j=r−2. Its rank exceeds r. The old pivot cannot send to it by the wall property of the chosen path. If it has no predecessor outside the old path and {u,z}, the pool size at its cut s is at most min(r−3,r−s+5)+7 plus the number of u,z in the pool. This last number is at most two at zero, at most one for 0<s<r, and zero at r. The charge is at most s below r and at most r+6 at r. Each case contradicts 2r+19. Choose an outside predecessor. Finally z has rank one, so its cut is zero, giving at least m+1=c+3 predecessors. Excluding the old path, u and the last chosen predecessor leaves a choice. This proves the needed simultaneous assignment.

UniformSix.embed and UniformSix.embedDual combine this result with the previous ranges. The same statement also records the earlier sufficient case r≥12 with at least two requests at w and arbitrary d, by Tariff.many. General F1, general F2, R1.H2 and Burr remain open.

## Formal checks

Lean 4.33.1 checked 64 declarations across 20 modules in these three passes, including adaptations of the earlier construction to the stronger low-rank charge. Only standard axioms appear in their checked dependencies. The main module names are FlexBoundary, FlexExtended, FlexExtendedRange, TightStage, TightPair and UniformSix. The numerical comparison is separate from the proofs.
