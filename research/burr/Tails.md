# Burr L13.4 BA · disjoint continuations after a failed leaf assignment

Rafael Jerônimo de Lima e Silva (@rafajero) with Codex, 15 December 2026. Partial result for [R1.H2](https://lefttosolve.com/p/opg-oriented-trees-in-n-chromatic-digraphs.R1.H2). Extends [AZ](Restart.md), [AY](Rebook.md) and [AX](Side.md). The OMA statement is due to @LAPRAI and [R1](https://github.com/lefttosolve2/open-math-agents/pull/81866) to @dogaozden. The earlier reservation arguments draw on [PR 290001](https://github.com/lefttosolve2/open-math-agents/pull/290001) by @zxcipo753 and [PR 287158](https://github.com/lefttosolve2/open-math-agents/pull/287158) by @rafajero.

## Theorems

Take x(c−1) → … → x(0) and x(r) → w, with 3 ≤ r < c. Add p leaves pointing to path vertices and t leaves pointing to w. Write a = c−1−r, d = p+t, k = c+1+d and h = max(0,⌊(r−1)/2⌋−p). A site is an index receiving a leaf. The source here means x(c−1) of the original path.

In any finite digraph with underlying chromatic number at least 2k−2, the tree and its global reversal occur as subdigraphs under either of the following sufficient conditions.

1. **One site besides the source at most, with t ≤ 3p+9.** Its location and the two multiplicities on the path are unrestricted. No source leaf is required. This covers the AZ obstruction for every b ≥ 13. In fact, for a single such site i, it suffices that i < r, or 2(c−1−i) ≤ r+2t+4, or 3(i+h+1)+4t ≤ 3c. See [allLengths and embed](BA/BAFull.lean) and [occupied](BA/BAFocus.lean).
2. **Several sites.** Assume the source receives a leaf, t ≥ 2, t+h ≤ a ≤ 4t+4, and every other site i satisfies r ≤ i ≤ r+2t+3 and 2(i+h+1)+3t ≤ 2c. There is no bound on the multiplicity at such a site. For example, take p=m, t=2m, r=8m+1 and a=6m+4 for m ≥ 5. All sites besides the source may lie anywhere from r through r+4. See [several](BA/BAFans.lean). The full test [Fans](BA/BABands.lean) also permits lower sites.

[Cross.contain and containDual](BA/BAGroup.lean) combine these alternatives with the earlier criteria. They include spanning subdigraphs. The embedding is injective and need only preserve arcs.

## Counting the three continuations

Use the asymmetric critical reduction and the balanced path from AX. Work in the residual range with a leaf at the source. Let g be the optimized original path, P its extension to length c+a in vertices, and S the indices of g sending to w. Let E consist of the in-neighbors of w outside the original base including w. Suppose the embedding fails. Write e=|E|. Then e<t. Using the actual value of e in the cut at w gives c+t ≤ |S|+h+1+e. Select the sender of zero-based rank r+t, at j=r+s with t ≤ s ≤ t+h. There are at least t senders before s. If i≥r, put X=i+s, N=c−1−X and let B count the old senders after X. Then

    B+e ≥ c−i−h−2.

This follows by charging r+t senders before j and at most i−r+1 between j and X. The inequalities are proved in [BAReserve](BA/BAReserve.lean).

Take the path starting at P(s), and at position i allow an arc P(y) → P(X) with X<y≤c, followed by consecutive vertices starting at y. Reserve t senders before s for w. The last vertex has d available in-neighbors by [jump](BA/BAJump.lean). If p−1 remain at i after making the reservation, the matching argument finishes. Thus for each y there are at most p−2 exceptions among the in-neighbors U of P(X) outside w and the prefix through X. The others must occur on the continuation. Cut zero at P(X) would give too many in-neighbors. At a positive cut the rank debit on the truncated path gives

    2(N+d)+s ≤ 2|U|+1.

See [gain and scarce](BA/BAGuard.lean). Compare y=X+1 with the largest admissible y≤c. Outside the two exception sets, the only earlier candidate in U is this largest y itself. All others are senders to P(X) in the open interval (c,c+s). When p≤t+2 their number exceeds 2N, using also the width of that interval. Taking the first, the last and a point between their length-N end intervals yields three starts separated by at least N. See [separate](BA/BASeparate.lean).

Now restore the original prefix through X, and use one of the three starts, taking exactly N vertices. The original pivot again sends to w. All B old senders after X become available. Each member of E is blocked by at most one continuation. If all three fail, 3B+2e ≤ 3(t−1). This contradicts e<t and 3(i+h+1)+4t ≤ 3c. The earlier bridge covers p>t+2 when the short-distance criterion fails. Cropping the original source gives the version without a source leaf. See [recover](BA/BATail.lean) and [crossed](BA/BACross.lean).

## Several sites and the boundary

In [forcePair](BA/BABands.lean), a missing arc throughout an interval of length L = max(0,⌈(r+s−i−2t−2)/2⌉) would pay for the request by AZ. Otherwise two such intervals, at opposite ends of the permitted range, supply starts separated by at least N. After returning to the original prefix, the price condition in Pair pays every later site. Earlier sites use the optimized prefix. Two disjoint continuations suffice under the stronger reserve inequality in [refund](BA/BARefund.lean). [Fans](BA/BAFans.lean) checks every shift that can arise from the choice of sender.

For b ≥ 23 take r=2b+1, a=b+19, p=2, t=16 and one request at the pivot. [Cross.remaining](BA/BALimit.lean) proves that the combined test fails on this presentation. This is a limitation of the criterion. F4, R1.H2 and the full conjecture remain open in this work.

## Verification

Lean 4.33.1 with Mathlib v4.33.1 and the selective OMA imports. See the [module order](BA/new_BA.txt), [kernel replay](BA/kernel_BA.txt), [axioms](BA/axiomas_BA.csv) and [signatures](BA/audit_BA.txt). All 31 named theorems across 16 modules have only standard axioms or fewer. The [profile checker](BA/check_BA.py) reruns AY and AZ. It covers all 15,135 previous profiles, including 40 previous misses. Of 1,898 additional profiles, 730 were already covered, 599 enter by Focus, 119 by Fans and 450 remain outside the implemented search. These are arithmetic tests of sufficient conditions. They do not sample hosts or estimate a proportion of F4.
