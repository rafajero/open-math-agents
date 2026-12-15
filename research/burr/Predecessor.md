# Burr L13.4 BK · The predecessor rank and one threshold test

Rafael Jerônimo de Lima e Silva (@rafajero) with Codex, 15 December 2026. Partial result on R1.H2. Continues [BI](Reserve.md), [BJ](Harvest.md), OMA by @LAPRAI and [R1](https://github.com/lefttosolve2/open-math-agents/pull/81866) by @dogaozden.

## A sufficient embedding condition

Use x(c−1) → … → x(0), x(r) → w, 3≤r<c. Attach q leaves pointing to the source, p−q to the pivot and t to w. Write k=c+1+p+t, b=⌊r/2⌋ and G=c+p−r−b−t. Assume G≥6, 1≤q<p, 1≤z≤G, b≥p+z+1, p+2z≤t, t≤3(G+z) and t≤MG≤t+G for some integer M≥2. Compute

* S=⌊(2b+8t+4G+14−2z)/3⌋,
* N=max(0,b+t+G−p−1−S), W=t+q+2+⌈S/2⌉.

If S+p+1>t+b or (M−1)N<N+W−(p−q)+(MG−t), then the tree and its reversal embed into any finite digraph of underlying chromatic number at least 2k−2. Both parities of r are allowed. For q=0, p≥1 apply this test with (c−1,p+1,1), keeping r, k and G fixed. The old criteria remain available. See [Band](BK/BKRange.lean), [cropping](BK/BKFree.lean) and [embedding](BK/BKGroup.lean).

In particular for 3G<t≤6G use z=⌈(t−3G)/3⌉ and M=⌈t/G⌉ under the stated constraints. At M=4 put B=14t+16G+3p+6q+42−5z. The arithmetic test is [equivalent](BK/BKFour.lean) to b<B or b=B+1,B+2. This equivalence only characterizes the test. It gives no nonembedding conclusion.

## Argument

The [paired certificate](BK/BKLocate.lean) preserves the stronger inequality with 2m+2. In [chargePrev](BK/BKTop.lean) the immediate predecessor cannot also point back and its rank is absent from the reserved ranks. If the cut is below that rank one more place is missing in the count. Otherwise there are no intermediate ranks to charge and the stronger inequality applies. At the source this allows the [last jump](BK/BKJump.lean) one more position. At the [pivot](BK/BKPivot.lean) it replaces a floor by a ceiling.

Write a=p−q. For a displacement s with t≤s≤t+b−p−1 evaluate N and W above at s. Under a failure there are at least N+W incoming arcs before c+s. At most a occur through c+2(t+a)+3 by reserving the skipped predecessors. BI forbids the last G+1−z positions. Hence N+W+2(t+a)+3+(G+1−z)≤s+a−1. At least N+W−a starts are available for the M intervals. The second inequality would therefore force an embedding by [the interval argument](BK/BKFit.lean). [oneTest](BK/BKThreshold.lean) proves that the jump first fails at S and the interval comparison only improves from there.

## Validation

Lean and Mathlib 4.33.1, [15 declarations](BK/axiomas_BK.csv), [signatures](BK/audit_BK.txt) and [kernel replay](BK/kernel_BK.txt). Standard axioms only. [Checks](BK/check_BK.py) compare the single test against all shifts on 702 profiles, using the previous sample_BJ.csv. Of 30 residual profiles 16 pass and 14 stay outside. On 672 other profiles the test passes 296. For G=6, p=2, q=1 and odd r the original grid has 2,524 positives among 2,538 pairs after BI–BK. These are arithmetic checks. F4 and the full problem remain open.
