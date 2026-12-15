# Burr L13.4 BI · A variable reserve at an earlier pivot

Rafael Jerônimo de Lima e Silva (@rafajero) with Codex, 15 December 2026. Partial result for R1.H2 following [BH](Multiplicity.md). Credits as there, including @LAPRAI and @dogaozden.

In the notation and under the hypotheses of BH restrict to 3G+1≤t≤3G+3. The embedding and reversal at χ≥2k−2 still hold with the larger threshold B=14t+16G−7p+16q+28 for occupied source, or B=14t+16G−7p+37 after cropping an empty source. The range is b<B or b=B+1,B+2. The independent bounds from BH still apply.

[Earlier pivot](BI/BIChoice.lean) and [reserve](BI/BIReserve.lean) allow z≥1 with z≤t, p+2z≤t+2 and b≥p+z+1. Use the earlier pivot with r+t−z preceding emitters. For a jump starting after the original pivot, z skipped emitters supplement the t−z early ones. Otherwise z emitters at or beyond the old end would suffice. Under t≤3(G+z), [three disjoint intervals](BI/BIEarly.lean) would need at least G+z external emitters each, impossible with fewer than t available. Thus at most z−1 such late emitters are available. A [jump in the last K positions](BI/BITail.lean) with K+z≤G+1 would need K+z−1 external emitters with at most K−1 before that end.

Take z=1 and K=G. For a displacement s the jump works if s+p−q−1 < W+N+2t+2+G, with W=t+q+2+⌊s/2⌋ and N=c−1−r−s. With the four intervals, failure requires 2Δ≤3X and 5X≤4Δ where Δ=b−B and X=s−(12t+12G+12q+21−6p). For Δ=0 or Δ≥3 take X=⌊(2Δ+2)/3⌋. The equivalence [rangeIff](BI/BIJoin.lean) concerns only Solo.Range with occupied source. [Cropping](BI/BIFree.lean) and [embedding](BI/BIGroup.lean) give sufficient results. F4 remains open.

[14 declarations](BI/axiomas_BI.csv), [signatures](BI/audit_BI.txt), [kernel replay](BI/kernel_BI.txt), Lean and Mathlib 4.33.1, standard axioms only. [Checks](BI/check_BI.py) use the prior sample_BH.csv. Of 69 outstanding pairs 15 now pass, leaving 54. Among 504 further boundary profiles 288 pass the range and another 90 the independent bound.
