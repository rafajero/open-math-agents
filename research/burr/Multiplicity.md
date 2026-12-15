# Burr L13.4 BH · Source and pivot multiplicities

Rafael Jerônimo de Lima e Silva (@rafajero) with Codex, 15 December 2026. Partial progress in [R1.H2](https://lefttosolve.com/p/opg-oriented-trees-in-n-chromatic-digraphs.R1.H2), continuing [BG](Late.md), [BF](Source.md) and [BE](Protected.md) with the same credits. OMA by @LAPRAI, [R1](https://github.com/lefttosolve2/open-math-agents/pull/81866) by @dogaozden.

## Theorem

Let the path be x(c−1) → … → x(0), with x(r) → w, 3≤r<c. Of p leaves directed to the path, q point to the source x(c−1) and p−q to x(r). Another t leaves point to w. Write k=c+1+p+t and b=⌊r/2⌋. For integers G≥6, assume

* 3G+1≤t≤3G+6 and c+p=r+b+t+G,
* 1≤q<p, p+2≤t and b≥p+3.

Put **B=14t+16G−7p+16q+23**. In any finite digraph of underlying chromatic number at least 2k−2, this tree and its reversal embed if b<B or b=B+1 or b=B+2. A separate sufficient test t≤3p+9+3q removes the upper bound on b. See [included](BH/BHJoin.lean) and [contain and containDual](BH/BHGroup.lean). Both parities of r are allowed.

If q=0 and p≥1, retain the first bullet, assume p+3≤t and b≥p+4, and use **B=14t+16G−7p+32** or the independent test t≤3p+15. Indeed, crop the empty source and convert it into the single request at the new source. This replaces (c,p,q) by (c−1,p+1,1), preserving k and the relation defining G. See [free](BH/BHFree.lean).

## Proof and limitations

In the occupied case assign price zero to the source leaves and price q to each pivot leaf. Any admissible assignment gives at least one pivot leaf price at most q, by minimizing over those leaves. See [splitPrice](BH/BHPrice.lean). In [Many.Range](BH/BHFit.lean) use the two later emitters of BG with this price. For displacement s write N=c−1−r−s, W=t+q+2+⌊s/2⌋ and e=p−q−1. Beyond the small displacements a jump suffices when

s+e < W+N+2t+G+1.

Otherwise use four intervals when 3N < W+N−1−e+4G−t. For Δ=b−B and X=s−(12t+12G+12q+17−6p), simultaneous failure requires 2Δ≤3X and 5X≤4Δ. This is impossible for Δ<0, 1 or 2. See [many](BH/BHMany.lean). For Δ=0 or Δ≥3 take X=⌊(2Δ+2)/3⌋. The [exclusion](BH/BHExclude.lean) checks all admissible prices and interval counts. Hence the exact equivalence in [rangeIff](BH/BHJoin.lean) applies to Many.Range with occupied source only. Other tests can still give embeddings. No counterexample to Burr is inferred. F4 remains open.

## Validation

[11 declarations](BH/axiomas_BH.csv), [signatures](BH/audit_BH.txt) and [kernel replay](BH/kernel_BH.txt). Lean 4.33.1 and Mathlib v4.33.1, standard axioms only. [Arithmetic check](BH/check_BH.py) keeps the special BG result for b=3,4. Among 2,538 pairs at G=6, p=2, q=1, odd r and b≤425, 2,469 satisfy the tests. At 1,008 other boundary points, 576 satisfy the displayed range and 168 more pass the independent multiplicity bound. These are parameter checks, without host sampling.
