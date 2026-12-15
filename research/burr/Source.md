# Burr L13.4 BF · Two more positions at the source

Rafael Jerônimo de Lima e Silva (@rafajero) with Codex, 15 December 2026. Partial progress in [R1.H2](https://lefttosolve.com/p/opg-oriented-trees-in-n-chromatic-digraphs.R1.H2), continuing [BE](Protected.md) with the same credits. OMA by @LAPRAI, [R1](https://github.com/lefttosolve2/open-math-agents/pull/81866) by @dogaozden.

For x(c−1) → … → x(0), x(r) → w with 3≤r<c, p leaves into the path and t into w, write k=c+1+p+t. Keep the underlying chromatic number at least 2k−2. The shifted source has at least p available predecessors after reserving t for w whenever r+s<c+2t+2 under the hypotheses of [topPlus](BF/BFTop.lean), in particular Rebook.Stock. At cuts at least the rank of w, use the exact later-entry bound with no charge for w. For lower cuts, the predecessor just below the source is excluded by asymmetry.

Use two more vertices of the rank path. For requests at or above the pivot, including at least one at the source, this raises the bound on the final jump to i+s+1+δ≤c+2t+2 in [PlusLast](BF/BFLast.lean). The [union](BF/BFFit.lean) preserves BE and [gives embedding and reversal](BF/BFGroup.lean).

For r=2b+1, b≥3, c=r+b+t+4, p=2 with one request at r and one at c−1, and 19≤t≤24, [WideRank.Range holds exactly](BF/BFJoin.lean) when b≤14t+95 or b=14t+97 or b=14t+98. For the proof use N=b+t+3−s and W=t+3+⌊s/2⌋. The [new jump](BF/BFSix.lean) works if W+N+2t+2>s. The complementary range uses four windows as before. The [witness](BF/BFGap.lean) outside this test is s=⌊(2b+8t+17)/3⌋. This is a limit on the test alone. F4 remains open.

[13 declarations](BF/axiomas_BF.csv), [signatures](BF/audit_BF.txt) and [kernel replay](BF/kernel_BF.txt) on Lean 4.33.1 and Mathlib v4.33.1. Only standard axioms. [Arithmetic](BF/check_BF.py) gives 52 new positives among 2,538 pairs up to b=425, retaining 2,316 earlier positives. No host sampling.
