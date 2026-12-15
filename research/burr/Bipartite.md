# Burr L13.4 BD · Uniform lengths at a single additional site

Rafael Jerônimo de Lima e Silva (@rafajero) with Codex, 15 December 2026. Partial result for [R1.H2](https://lefttosolve.com/p/opg-oriented-trees-in-n-chromatic-digraphs.R1.H2), continuing [BC](Adaptive.md) with the same credits. OMA statement by @LAPRAI, [R1](https://github.com/lefttosolve2/open-math-agents/pull/81866) by @dogaozden.

## Theorem

Take a path x(c−1) → … → x(0), the branch x(r) → w with 3≤r<c, p leaves pointing to the path, and t leaves pointing to w. Write d=p+t and k=c+1+d. If the path leaves point to the source and at most one other site i, **t≤3p+12** suffices for embedding and global reversal in any finite digraph with underlying chromatic number at least 2k−2. The source may receive zero leaves. There is no length restriction. See [allLengths, embed and embedDual](BD/BDFull.lean). The previous bound independent of both lengths was 3p+9.

The new criterion retains Packing.Scope and adds [Focus](BD/BDFocus.lean). For the same single-site hypothesis it suffices that i<r, or 2(c−1−i)≤r+2t+4, or

    3(i+max(0,⌊r/2⌋−p))+4t ≤ 3c.

The [pivot corollary](BD/BDPivot.lean) applies in particular with one request at the source, another at the pivot, and sixteen at w. It resolves all b≥1 with r=2b+1 and c=r+b+20, including b=298 and all b≥301 excluded by the old test on this presentation. The former equivalence for Packing.Scope is unchanged.

## Proof

1. Start from [PairStage.seed](BC/PairStage.lean). In positive stages a tie at rank s+1 can be broken using the tied successor and a successor at s. Every propagated predecessor starts at rank at least three. Thus the modified invariant survives [enrollment](BD/BDEnroll.lean) and [iteration](BD/BDRank.lean). Rank one remains bipartite. Color it with colors 1 and 2, then rank j>1 with j+1. This costs at most q+1 colors up to rank q. [fullFork](BD/BDPaint.lean) gives the previous certificate and 2m+2≤2I+q with m=c+d−2 and I the number of incoming neighbors in the permissible pool.
2. Rank two may have just one descending edge. [pair](BD/BDPair.lean) retains the fact that one selected successor has rank 2r−2. When the last choice on the descending arm starts at rank two, the other branch has rank 2r−2. The unique descending choice is safe. This gives the [balanced frame](BD/BDBalance.lean).
3. With a request at the source and all requested sites at or above r, a failed embedding forces the rank of w below r. Thus q≤r−2 and I≥c+d−⌊r/2⌋. The number of emitters on the path plus the number off the frame is at least this large. See [stock](BD/BDStock.lean) and [locate](BD/BDLocate.lean). For odd r this saves one unit in the former bound. [Recovery](BD/BDTail.lean) only has to pay at actual requested sites.
4. Put H=⌊r/2⌋−p in the residual case, where H≥1. Apply the earlier three separated starts with the improved reserve inequality. If all three fail, writing E for the external emitters and B for the number of available later path emitters, we have B+#E≥c−i−H and 3B+2#E≤3(t−1). Since #E≤t−1 this contradicts 3(i+H)+4t≤3c. See [crossed](BD/BDCross.lean). The previous short-arm case covers the complementary positions when t≤3p+12. Cropping an empty source and converting it to a leaf transports this to all placements in the theorem.

## Validation and limit

Lean 4.33.1, Mathlib v4.33.1, selective OMA imports. [25 declarations](BD/axiomas_BD.csv), [signatures](BD/audit_BD.txt), [kernel replay](BD/kernel_BD.txt). Standard axioms only. The [arithmetic check](BD/check_BD.py) uses sample_BC.csv from the cumulative archive. All 17,315 earlier profiles pass, with 21 gains. Another 80 pivot profiles pass. In 78 stress tests with t=19,20,21, r=2b+1, 400≤b≤425, c=r+b+t+4 and p=2, the added Focus test fails. Only that arithmetic condition was tested on the stress cases. No counterexample is inferred. F4 and the unrestricted conjecture remain open here.
