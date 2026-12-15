# Burr L13.4 AL — unrestricted remaining targets at arm length six

Partial result for [R1.H2](https://lefttosolve.com/p/opg-oriented-trees-in-n-chromatic-digraphs.R1.H2), statement by @LAPRAI. This extends [AK](MovingWindow.md). Neither R1.H2 nor Burr is settled here.

Put c=r+7. Start with x(c−1) → … → x(0) and x(r) → w. Add d incoming leaves, one at x(c−1) and one at w. Write k=c+1+d.

**For r≥16 every remaining leaf may point to any path vertex or w, with arbitrary repetitions.** No ordering assumption on the requests is needed. For 12≤r≤15 it suffices that each path target j satisfies j<r or 2j≥r+18. In both cases every finite digraph of underlying chromatic number at least 2k−2 contains the tree, and also its global reversal.

## Repeated requests

Use the critical orientation and tightened rank construction from AK, now with m=c+d−1. First suppose every other request is at i=r−1. The source and tip have lists of size at least d. If the remaining list has size at least d−2, Hall suffices.

Otherwise it has at most d−3 elements. At most d−3 external predecessors can contribute at any cut. Subtract twice this number from the rank inequality 2m+1 to recover 2r+19, exactly the threshold in AK. Thus the cut is seven with c−1 internal predecessors in the pool. The inequality forces exactly d−3 external predecessors, all in the pool, and charge seven. As in AK, all possible internal predecessors are in the pool too. There is no incoming neighbour of rank one through seven, hence an outgoing neighbour Z of rank one.

Shift the pivot to p(i), use Z as tip and prepend a unit descending neighbour U of p(0) at index zero. The old source supplies its own leaf. The new repeated target is p(r−2). Outside the old path and {U,Z} it has at least d−2 predecessors, since a deficit again subtracts at most 2(d−3) from the rank bound and gives the same contradiction as AK. Choose d−2 distinct ones. Z has at least c+d predecessors and only c+1+(d−2) vertices are excluded, leaving a tip leaf.

## Any remaining targets

Use the earlier Tariff schedule on its own frame. A loss n means a list of size at least d−n. The source and tip cost zero. Every allowed target costs at most three, and every one other than i costs at most two. Indeed for j<r the binding test is (j−1)⁺+min((j−1)⁺,5)+2≤r+2n. For j≥r put e=0 at r and e=1 above it. The tests are r+6+2e≤j+4+2n and r+24+2e≤2j+4+2n. These hold for n=2 when r≥16 or 2j≥r+18.

If any third request costs at most two, use losses 0,0,2 and then 3 for every remaining request. Otherwise every remaining request is at i, the previous case. The proof also covers the two-leaf case directly.

Lean 4.33.1. In namespace BurrP1.Twin.Spine, see FreeSix.repeated, FreeSix.unrestricted, FreeSix.embed and FreeSix.embedDual. The last two pass to arbitrary digraphs and include the previously proved UniformSix range. Fifteen theorems checked in nine modules, with standard axioms only.