# Burr L13.4 AR–AT — two more arm lengths and an improved tip bound

Partial result by @rafajero for [R1.H2](https://lefttosolve.com/p/opg-oriented-trees-in-n-chromatic-digraphs.R1.H2), statement by @LAPRAI. This extends [AO–AQ](AllCuts.md). Neither R1.H2 nor all of F1 is claimed.

## Statement

Let x(c−1) → … → x(0) be a path with x(r) → w, c=r+a+1, r≥3. Add d leaves pointing to vertices of this base. Put k=c+1+d. Write p for the number of leaves pointing to the path, including repetitions. F1 requires a leaf at the source x(c−1), a leaf at w and the following order condition. The price h(j) of a path request is 1 below r, floor((a−1)/2) at r, and floor((c−j)/2) above r. Each path request has at least h(j) path requests of strictly smaller price.

Every finite digraph whose underlying graph has chromatic number at least 2k−2 contains the resulting tree as a subdigraph, also after global reversal, in each of these cases.

* a≤8. The previous uniform guarantee was a≤6.
* a=9, except possibly p=2 with r in {9,10}.
* r≥4, 2≤a≤r and 2a≤r+2p+3. One can also allow a=r+1 odd. More generally the length comparison can be replaced by the following test at every requested index j≥r, with e=0 for j=r and 1 otherwise.

      r+2a+2e ≤ 2j+2+2h(j).

The host may have opposite arcs. Work in an asymmetric critical subrelation as before. The estimates below are simultaneous on one frame in each construction. A loss n at a target means that at least d−n predecessors lie outside the entire base.

## AR

Minimize the pivot rank among forks, then minimize the rank at r−1 for this pivot. A violation of the overlap condition in the earlier construction would produce a fork with strictly smaller pivot. The earlier path estimates therefore survive. A failure of the tip estimate at 2a≤r+2n+1 forces every upper path vertex, including the pivot, to point to w from a higher rank. The chain ending at w and two high out-neighbors then give a fork rooted below the chosen pivot. This gives loss two at w for 2a≤r+5. For p=2 the other path request besides the designated source has price at most one. Assign losses 0, 1 and then 2 at every tip. This resolves the remaining a=7 case.

## AS

In the notation of AO–AQ, write m=c+d−1, I for the number of predecessors in the cut pool and δ for the number of predecessors of rank above the cut and at most the target rank. At the terminal cut t=r maintain a second inequality in addition to the earlier one.

    2m+1+2δ ≤ 2I+r+2a.

At enrollment, require both certificates. If either bound prevents enrollment, color the marked neighbors using either the earlier bound with the remaining incoming neighbors charged individually, or the global palette of r+2a colors. Rank propagation preserves all old positive descents and the doubled charge cannot grow at an old certificate. At j≥r this cancels both units for each earlier internal sender. Below the terminal cut the simple charge suffices. This proves the displayed price test. The AR tip estimate then suffices when 2a≤r+2p+1.

## AT

Write b for the number of out-neighbors of rank strictly above r and strictly below the current rank. Add a third inequality at the same terminal cut.

    2m+1+δ ≤ 2I+r+b.

When a vertex enters, its rank exceeds the ranks of all its previously marked out-neighbors. The same descent preservation keeps those contributions available. Prefer forks with tip rank strictly below pivot rank if any exist, minimizing pivot rank within the preferred class. A lower pivot with a long enough increasing chain cannot have two lower high out-neighbors, since this would yield a preferred fork. This controls b at the lower path vertices and, whenever the chain exists, at w. The upper price estimate still holds on this new frame. Every requested lower index has loss at most one.

At the tip take n≥1 and 2a≤r+2n+3. Let E consist of internal predecessors of w of strictly higher rank. Only upper indices can belong to E. At a nonterminal cut, the simple charge and |E|≤a+1 suffice. At the terminal cut, if |E|≤a−1 the doubled inequality suffices. Otherwise E contains the pivot or its immediate upper neighbor. In the first case append w below the pivot, in the second append w below x(r+1). Both constructions supply a chain of length a ending at w. Thus b≤1 and the third inequality suffices, using at most c internal senders and at most a+1 uncharged ones.

Take n=p. Subfamilies consisting of tip requests have enough choices. In any other subfamily, a path request of minimum price has enough choices by F1. Hall gives the leaves. For a≤9 with only one path request use the earlier single-source bounds when needed. Together with CompleteNine for r≤8 this yields the first two bullets.

## Validation

Local Lean 4.33.1, reduced OMA statement imports. See Pivot.throughSeven, DoubleCut.fitAt, DownCut.fitIndices, DownCut.smallArms, DownCut.throughEight and DownCut.embed / embedDual in the BurrP1.Twin.Spine namespace. Sources and logs are in the project archive Burr_L13_AT.zip. This is a research note, without a claim of priority or official acceptance.
