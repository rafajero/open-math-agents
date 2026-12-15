# Burr L13.4 · mixed leaves at a fork

Rafael Jerônimo de Lima e Silva (@rafajero) with Codex, 15 December 2026. This extends [AW](ArmFree.md) and the fixed-core result [MR](AX/BurrMixedReserve.lean). The OMA statement is credited to @LAPRAI and the [non-path reduction](https://github.com/lefttosolve2/open-math-agents/pull/81866) to @dogaozden. MR credits @zxcipo753 for the leaf reservation and completion idea in [PR 290001](https://github.com/lefttosolve2/open-math-agents/pull/290001) and @rafajero for the exclusion argument in [PR 287158](https://github.com/lefttosolve2/open-math-agents/pull/287158).

## Statement

Use x(c−1) → … → x(0), x(r) → w, 3 ≤ r < c and a = c−1−r. Attach d new leaves by one arc each, from the leaf to a path vertex or to w. Count t at w and p = d−t on the path. Put k = c+1+d and h = max(0,⌊(r−1)/2⌋−p). All counts include multiplicity.

**One consequence.** Suppose x(c−1) receives a leaf. Let I consist of all other requested path indices. Suppose I lies in [r,c−2] and its diameter is at most both t and p+2−t. Then every finite digraph with underlying chromatic number at least 2k−2 contains a copy and also a copy with all arcs reversed. This includes t = 1 with one arbitrary repeated index at or above the pivot besides the source. In particular it settles the example left open at the end of AW for every r and a. The host may have opposite arcs.

The [combined theorem](AX/AXCovered.lean) uses an explicit disjunction, [Coverage](AX/AXCombined.lean). In addition to the earlier sorted criterion and the consequence above, any of the following suffices.

* r ≤ 2p+3, or 2a ≤ r+2t+4.
* Every path request i satisfies r+h ≤ i+t+2.
* The source x(c−1) receives a leaf. For every i in I failing r+h ≤ i+t+2, we have i ≥ r and i+2t+h < c. For each such i, every j in I satisfies j ≥ r and either j ≤ i+t or r+c ≤ i+j+2t+3.

The first two criteria allow an empty source by cropping. See [Region](AX/AXRegion.lean) and [Bridge](AX/AXTail.lean) for the exact definitions. This is partial progress on [R1.H2](https://lefttosolve.com/p/opg-oriented-trees-in-n-chromatic-digraphs.R1.H2).

## Proof outline

Work in the asymmetric critical subdigraph. Use the unified rank certificate of AV with m = c+d−2. The spine has positive strictly increasing ranks bounded by r−1+i. The tip has positive rank W. A request list contains incoming neighbours outside the copy of the spine and w.

1. **Uniform ranges.** In a minimum-pivot frame, if W ≥ r then any sender below the pivot ranked above w has rank W+1. Otherwise a unit descent and w lower the pivot. The certificate then gives at least d−1 external options at w. If r ≤ 2p+3 and w has fewer than t options, the inequalities force r = 2p+3, W = r−1 and every position except 0 sends to w with its maximum allowed rank. Shifting by t+1 frees positions 1 through t. Position 0 is still available for the path requests. The source gains an extra choice and the remaining lists suffice by Hall. Short arms use the sorted criterion. See [AXHigh](AX/AXHigh.lean), [AXRigid](AX/AXRigid.lean), [AXReach](AX/AXReach.lean) and [AXFit](AX/AXFit.lean).

2. **Local optimization.** For the general shift, optimize just the part below the pivot. At a lower target i use a longest descending path avoiding w. If its length is below r, the two rank intervals of AV apply. Otherwise truncate it to length r−1. The optimization now excludes chords to i from positions i+2 through r. Counting earlier senders and low neighbour ranks in disjoint intervals gives at least d−1 choices. AW gives d at and above the pivot. A full source list lets us finish if w has t external options. See [AXAny](AX/AXAny.lean).

3. **Many senders.** Choose a frame on a longer path as in [AXBalance](AX/AXBalance.lean). Either W < r or all lower ranks are at most W. The latter alternative rules out a shortage by the debit in [count](AX/AXHigh.lean). In the former case the cut q at w satisfies q ≤ r−2. If there are fewer than t external options, at least c−h of the original c positions send to w, since twice the number of missing senders plus 2p is at most q+1. This conclusion survives the local optimization. See [dense](AX/AXWindow.lean).

4. **Shift and reserve.** A sending pivot r+s can be selected with s ≤ t+h and at least t senders strictly before s. Reserve t of them. The path now starts at s. For a positive cut at position i+s, count on the full path of length c+s. The AW estimate gives 2(d−E) ≤ r+1+s−i for the number E of remaining choices. Hence E ≥ p−1 if r+h ≤ i+t+2. At cut zero exclude just the actual window, w and the t booked vertices. The source has p choices. [AXBook](AX/AXBook.lean) uses MR to match the remaining requests. See [AXBooked](AX/AXBooked.lean) and [AXMove](AX/AXMove.lean).

5. **Forced chord.** Choose the sender of zero-based order r+t. In addition to t senders before s, there are t after i+s whenever i ≥ r and i+2t+h < c. If position i+s has no incoming arc from the extension beyond the old end, its original AW list still works. Otherwise take such an arc from y ≥ c to K = i+s. Keep the original path through K and skip to y. Reserve t skipped senders for w. The new displacement b = y−K−1 is at most c−i−1. The unchanged prefix pays for any continuation of the required cardinality, by applying AW on a truncated frame with the unused length added to the leaf budget. For j > K the remaining inequality in Bridge gives r+b ≤ j+2t+2. The source again has a full list. See [AXSplit](AX/AXSplit.lean), [AXFill](AX/AXFill.lean), [AXLeap](AX/AXLeap.lean) and [AXTail](AX/AXTail.lean).

6. **Clustered targets.** If the last distance condition i+2t+h < c fails at a clustered target, the diameter bound makes every sorted loss at most t+1. The source has zero loss and each tip request has loss one, which pays for all remaining requests. Otherwise the first diameter bound yields Bridge. See [AXCombined](AX/AXCombined.lean).

## Limits and validation

For r ≥ 10, a = r+5, take one leaf each at x(0), x(r), x(c−1) and w. The sorted loss at the pivot exceeds three. The low request violates the shift and chord criteria. This witnesses a limitation of these estimates. It gives no counterexample to the embedding statement. The remaining task includes low requests and separated targets on the same path.

Lean 4.33.1, Mathlib v4.33.1. [Signatures and definitions](AX/audit_AX.txt), [axioms](AX/axiomas_AX.csv), [kernel replay](AX/kernel_AX.txt). The 40 declarations from 22 AX modules and the 9 earlier MR declarations were checked separately. Only standard axioms occur. [Integer tests](AX/check_AX.py) can be regenerated with an output CSV filename. These test the hypotheses of the theorems, independently of the Lean proof.
