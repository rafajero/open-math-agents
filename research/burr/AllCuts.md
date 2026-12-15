# Burr L13.4 AO–AQ — charging internal predecessors at all cuts

Partial result by @rafajero for [R1.H2](https://lefttosolve.com/p/opg-oriented-trees-in-n-chromatic-digraphs.R1.H2), statement by @LAPRAI. Extends [AM–AN](MixedSix.md). The general conjecture and the general F1 family remain open in this work.

Use a path x(c−1) → … → x(0), a branch x(r) → w, and d additional leaves, each pointing to a vertex of this base. Set c=r+a+1 and k=c+1+d. A finite digraph of underlying chromatic number at least 2k−2 contains each shape below, also after global reversal. The copy need not be induced. Opposite arcs in the host are allowed.

F1 (Tier.First) requires a request at the source x(c−1), a request at w and the following order condition. The price at j is 1 below r, floor((a−1)/2) at r, and floor((c−j)/2) above r. Each path request of price h requires at least h path requests of strictly smaller price. Count leaves with multiplicity.

* For r≥3, F1 holds throughout a≤6. At a=7 only r=9 is left by the uniform bounds, since the earlier CompleteNine theorem also covers r≤8.
* For a≥6 and r≥2a−3, F1 suffices. At r=2a−4 it still suffices if (i) a is odd, or at least two leaves point at w, or none points at x(r), and (ii) a≤d+7 or at least two leaves point to the path.
* Without F1, for a≥2 and r≥4, **all** requests are free when r≥max(2a+1,3a−3). With one designated source request the bound becomes max(2a−2,3a−5). With designated requests at the source and w it becomes max(2a−2,3a−7). At a=6 these three sufficient thresholds are 15, 13 and 11. None is claimed optimal.

## The common lists

Pass to an asymmetric critical subrelation using Relay.critical. Put m=c+d−1. The rank construction of TightStage.branch uses a cut t≤r, a pool consisting of the zero ranks and the ranks above t, and a cost C from TightRank. For each positive vertex x the strengthened certificate supplies such a t below f(x) with

    2m+1 + #{h → x : t < f(h) ≤ f(x)} ≤ 2 |in_pool(x)| + C(t,x).

AO first establishes the extra term at t=r. To raise the tail of a nondecreasing arc in the absence of a strictly descending positive return path, propagate the increase backwards along strict descents using well-founded recursion. Preserving every positive descent prevents a new charge at an old certificate. AP extends the charge to every cut, including zero. A newly marked vertex can incur the charge, so the unmarked-vertex bound allows one unit per predecessor above the cut. The palette argument reserves those predecessors accordingly. See APStage, APEnroll, APRise, APPeak, APPalette and APBranch.

On the same chosen path and tip, loss n means at least d−n available predecessors outside the base. In counting internal predecessors, path vertices of lower index that send into a path target already contribute to the extra term when in the pool. APLower and APUpper use this saving. For r≥4 and a≥2 the following sufficient inequalities define AllCuts.Due, with truncated subtraction.

* At j<r require a+1≤r+2n and min(j−1,a−1)+min(a,r−j)+2≤r+2n.
* At j≥r require r+3a+2e≤2j+3+2n, where e is zero at r and one otherwise.
* At w require 2a≤r+2n.

AllCuts.fit applies Hall if each request of loss n has at least n requests of strictly smaller loss. Indeed in a nonempty subfamily a minimum-loss request has at least as many choices as the size of that subfamily. For the free ranges assign losses 0 to all, or 0 at the designated source and 1 elsewhere, or 0 and 1 at the two designated requests and 2 elsewhere.

## Paying from F1

With two or more path requests, keep prices 0 and 1 unchanged, and add the number of tip requests to every higher price. Give each tip loss 1 if 2a≤r+2, otherwise 2. The cheapest path request other than the designated source has price at most one by F1. Thus the tip can be paid, and all tips count towards each higher loss. Substitution gives the bounds above (AQFirst). At r=2a−4 with an even arm the pivot may need the second tip.

With only one path request, the tip may lack a second cheap request. AQSolo prefers a fork whose pivot rank is no greater than the tip rank. Failing that it minimizes the tip rank. Within the preferred class minimize the rank at index r−1. This preserves the bounds needed for the source and tip. At r=2a−3, if the tip loss were greater than one, the critical cut must be r, the entire upper arm including the pivot must send into the tip with strictly greater ranks, and the tip must have multiple high out-neighbors. The tip followed backwards by the pivot and the upper arm now supplies a new chain, avoiding its out-neighbors by asymmetry. A unit descent and another high out-neighbor give a preferred fork or contradict minimum tip rank. At r=2a−4 use Trail.single instead under the stated size condition.

## A failure of the numerical criterion that can be repaired

For a=7, r=9, exactly three path requests and any positive number of tip requests, every path price is at most two. Unless index 12 occurs, give each path request its price and each tip loss three. When index 12 occurs, both that request and every tip require loss at least three under Due, leaving only two cheaper requests. AQThree certifies F1 and failure of Pay for (16,0,12,w).

The two lists cannot both be this bad on the actual frame. If w does not send to x(12), remove the surcharge 2e in the upper estimate, so x(12) has loss two. Otherwise x(12) cannot send to w by asymmetry, so the tip inequality improves to 2a≤r+2n+2 and w has loss two. Use the better list third, after the source and the other cheap path request. Loss three suffices for all remaining lists. This proves the copy in both cases (AllCuts.nineSwap in AQSwap).

Consequently for a=7 and r≥3 the only case left by this uniform statement is r=9 with exactly **two** path requests. One is covered by Trail.single and at least four by CompleteNine. Some two-request instances may already be covered by earlier individual results.

## Verification and scope

Lean 4.33.1 with local reduced OMA statement imports. The final declarations are BurrP1.Twin.Spine.Charged.embed and embedDual in AQFinal. The free ranges enter through AllCuts.Pay. This note gives the argument, with the Lean sources and audit logs in the project archive Burr_L13_AQ.zip. No priority claim or official proof submission.
