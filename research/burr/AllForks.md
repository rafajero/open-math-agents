# Burr · one fork with arbitrary incoming leaves

Rafael Jerônimo de Lima e Silva (@rafajero), with Codex · 15 December 2026 · BURR-P02.1.4-L13-BN

## Theorem

Let D be a finite digraph of underlying chromatic number at least 2k−2. Start with a directed path x(c−1) → … → x(0). Choose **any** 1 ≤ r < c and add a vertex w with x(r) → w. Add d further distinct vertices, each with one outgoing arc to any vertex of the path or to w. Their targets can repeat and d may be zero. Put k = c+1+d. Then D contains this oriented tree, and also its reverse, as subdigraphs.

[Fresh.allForks and Fresh.allForksDual](BN/BNUnified.lean) prove the slightly stronger formulation allowing any subset of the specified arcs. The branch can start at the source. [Fresh.contain and Fresh.containDual](BN/BNAll.lean) are the new result for r ≥ 3 (F4). The combined statement reuses Fork.embed and Bridge.second for r = 1 and 2. This is a family within the research on [R1.H2](https://lefttosolve.com/p/opg-oriented-trees-in-n-chromatic-digraphs.R1.H2). The arbitrary oriented tree problem remains open in this work.

## Proof guide

Pass to an asymmetric orientation preserving the underlying chromatic bound. Write a = c−1−r, t for the number of requests at w, and p = d−t. In addition to the short terminal cases (Chord), the previous proof supplies t = 0 (ArmFree). If no request targets the source, crop off the source and treat it as a request at the new source (Notch.crop). It suffices to solve r ≥ 4, a ≥ 2, p ≥ 1 with a request at the source, and t ≥ 1.

* **Short arm.** [Fresh.fit](BN/BNFit.lean) covers a ≤ r+2t+3. Start with a peak with m = c+d−2 and cuts below r. Keep the low ranks and separate the high classes needed by the fork. A second ordering lets us insert vertices while retaining the original entry estimates on old vertices. The finite coloring argument forces the stages to reach the required length. Trace the branch, minimize the lower path and charge the internal senders. The entry estimates at the path and tip give a simultaneous choice of distinct external vertices by Hall's theorem. See [layers](BN/BNLayers.lean), [transfer](BN/BNOrder.lean) and [assembly](BN/BNFit.lean).
* **Long arm.** Set h = max(0,⌊(r−1)/2⌋−p). [Retry.freeRestart](BN/BNLong.lean) works for a ≥ 2h+2t. Assuming failure, use the earlier long trail and shortage estimate. At most h positions among the first c fail to send to w. When reserving the next t senders, charge only the missing positions actually crossed. The next shift inherits that count. Minimize the lower path with the reference trail available for replacements. A forbidden shortcut would improve this choice. Excluding two intervals of internal senders gives the remaining external neighbors. See [exact count](BN/BNGap.lean), [minimization](BN/BNLoose.lean) and [two intervals](BN/BNDual.lean).
* **Overlap.** Since 2h ≤ r−1, the two ranges cover every arm length. The final embedding joins the disjoint injections, returns to D and uses reversal of D to obtain the dual.

## Checks and provenance

Lean 4.33.1, project Mathlib cache and local OMA statement definitions. [Axiom report](BN/axiomas_BN.csv) and [kernel log](BN/kernel_BN.txt) cover 22 new modules and 61 theorems. The only dependencies reported by Lean are propext, Classical.choice and Quot.sound. BNJump and BNShort are independent auxiliary work. [Arithmetic regression](BN/check_BN.py) covers the previous 2,538 rows plus 1,120 boundary cases. Its role is to check the split independently. The proof is uniform in all parameters.

Previous [BM commit](https://github.com/rafajero/open-math-agents/commit/62277a004c967672ba88b502c4a1daab73c5c43a). Context and credits include the OMA statement (@LAPRAI), [R1 by @dogaozden](https://github.com/lefttosolve2/open-math-agents/pull/81866), [leaf reservations by @zxcipo753](https://github.com/lefttosolve2/open-math-agents/pull/290001), [earlier work by @rafajero](https://github.com/lefttosolve2/open-math-agents/pull/287158) and the [general-bound literature](https://arxiv.org/abs/2402.19351). No claim of priority or official acceptance.
