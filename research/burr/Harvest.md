# Burr L13.4 BJ · Reserving the skipped predecessors

Rafael Jerônimo de Lima e Silva (@rafajero) with Codex, 15 December 2026. Partial progress in R1.H2 after [BI](Reserve.md) and [BH](Multiplicity.md). Credits as there including @LAPRAI and @dogaozden.

Consider x(c−1) → … → x(0), x(r) → w with 3≤r<c. Let q leaves enter x(c−1), p−q enter x(r), and t enter w. Write k=c+1+p+t, b=⌊r/2⌋, G=c+p−r−b−t. Suppose G≥6 and 3G<t≤4G. Let z=⌈(t−3G)/3⌉. Assume 1≤q<p, p+2z≤t and b≥p+z+1. Set B=14t+16G+3p+6q+33−5z. Then b<B or b=B+1,B+2 suffices for embedding and reversal in finite digraphs of underlying chromatic number at least 2k−2. Independently t≤3p+9+3q suffices. For q=0 use p≥1, p+1+2z≤t, b≥p+z+2 and B=14t+16G+3p+42−5z or t≤3p+15 by cropping.

Set a=p−q. On an [extended path](BJ/BJPath.lean) the original pivot is at x=r+s. More than a incoming arcs from positions in (x,c+2(t+a)+2] would let us [jump](BJ/BJJump.lean) to the last such position, leaving a skipped predecessors for the pivot. Together with t reserved predecessors of w they have distinct ranks preceding the source. The [source bound](BJ/BJTop.lean) and [disjoint lists](BJ/BJStock.lean) finish the embedding.

Otherwise let N=c−1−r−s, W=t+q+2+⌊s/2⌋, K=G+1−z. For large s the ordinary edge gives at least N+W incoming arcs before c+s, while [BI](Reserve.md) forbids the last K positions. Thus [counting](BJ/BJGap.lean) forces N+W+2(t+a)+2+K≤s+a−1. Together with failure of the four intervals this requires 2Δ≤3X and 5X≤4Δ where Δ=b−B, X=s−(12t+12G+4q+2p+25−4z). If Δ=0 or Δ≥3 use X=⌊(2Δ+2)/3⌋. See [equivalence](BJ/BJJoin.lean) for Harvest.Range with occupied source, [cropping](BJ/BJFree.lean) and [embedding](BJ/BJGroup.lean). The range test is sufficient for embedding. F4 remains open.

[19 declarations](BJ/axiomas_BJ.csv), [signatures](BJ/audit_BJ.txt), [kernel replay](BJ/kernel_BJ.txt), Lean and Mathlib 4.33.1, standard axioms only. [Checks](BJ/check_BJ.py) use sample_BI.csv. Of 54 outstanding pairs 24 now pass and 30 remain. Among 504 further arithmetic profiles 288 pass the range and 54 more pass the independent bound.
