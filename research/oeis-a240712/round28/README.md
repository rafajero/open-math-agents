# R28 — Adjacent mixed targets in A240712

H2 is the unbounded A240712 assertion. R25 reduces it to the existence of a mixed witness at every n in E*, the set of indices n>300 left after removing all homogeneous gap-6 and gap-12 witnesses, including the near-diagonal cases. R28 treats n,n+3 both in E*. Isolated residual indices are still open.

## Exact alternatives

Write T=2n and L=T−18. Base(S) means that a,a+6 and b,b+12 are prime with a+b=S. A single rectangle supports all four sums a+b+{0,6,12,18}. The pair T,T+6 is covered by mixed witnesses iff some common base sum T−12,T−6,T exists, or BOTH L and L+24 exist (potentially different rectangles). This identity holds for an arbitrary predicate P. In adjacent residuals, every common rectangle requires both left endpoints to have a 6-neighbour and no 12-neighbour. At T−12 the right upper endpoint must be exclusive to 12, at T the lower right endpoint must be exclusive to 12, and at T−6 both must be. The last case uses only the two residual hypotheses. The other right endpoint can fail purity in the abstract model: for T=a+b take n=303,a=601,b=5 and P={a,a+6,b,b+12,b+18}; for T=a+b+12 take n=305,a=587,b=11 and P={a,a+6,b,b+12,b−6}.

Suppose no common base sum exists and a+b=L, c+d=L+24 are witnessed. Then a+12,b+24,c−6,d−12 cannot belong to P (natural-number subtraction, P(0) false). Cross-pairing and residuality at n alone forbid c−a in {−12,−6,0,6,12,18,30}. If 3 does not divide n, the starting residues of prime pairs are 1 or 5 mod 6 (2,3 cannot start either gap). The two equal even sums mod 6 force c≡a mod 6. Hence c≤a−18, or c=a+24 with d=b, or c≥a+36. Each boundary value survives in an explicit finite predicate made of genuine primes; none is a counterexample for the full prime predicate. In the table P is the union of {a,a+6,b,b+12,c,c+6,d,d+12}. Exhaustive enumeration within P finds neither homogeneous target and no common base.
 
|c−a|n|a|b|c|d|
|---:|---:|---:|---:|---:|---:|
|−18|485|23|929|5|971|
|24|313|7|601|31|601|
|36|416|5|809|41|797|

## Prime checks and pointwise arithmetic condition

check.py reruns the R27 fully exclusive rectangle test for 301..24000, extracts the 423 misses, and separately uses the R27 last 1000 and a fresh interval 24001..25000. It exhibits a nearby gap-6 center for both n and n+3 in every row. Catalogues share the same lower gap-6 bases across all five alignments. Fixed catalogues have the first 4, 16 or 32 bases. The adaptive catalogue takes up to floor(sqrt(n)) increasing starts passing the cutoff-17 screen for at least one of the five complementary gap-12 pairs. Right partners must be ≥2. The budgets differ. The exhaustive control uses sumsets of all starts in range. In purity mode only the forced endpoints for each alignment are filtered. For the two extremes this imposes purity on the two summands actually used at the corresponding target. This is a diagnostic on ordinary primes; finite failures of the filtered conditions do not disprove H2.

|domain and catalogue|mode|common|extremes only|lower only|upper only|neither|
|---|---|---:|---:|---:|---:|---:|
|fresh, first 32|ordinary|947|12|9|9|23|
|fresh, adaptive|ordinary|1000|0|0|0|0|
|fresh, adaptive|forced purity|991|9|0|0|0|
|fresh, exhaustive|forced purity|1000|0|0|0|0|
|423 prior misses, exhaustive|forced purity|99|166|63|58|37|

At n=24022 the fixed 32 ordinary anchors find only the two extreme sums, with (a,b)=(157,47869),(193,47857); enlarging the pool gives the common base pair (331,47701). results.csv also records the winning common alignments by first anchor rank, allowing ties. The exhaustive bitset has no rank. These are different left catalogues from the R27 Q6 endpoints.

For either extreme S independently, screen to anchors with rough b=S−a and b+12. Give each surviving anchor one label per side and prime factor r≥19, r²≤the partner, r dividing the partner. A row with zero labels is an actual prime pair. The naive loss bound charges every factor incidence. For a chosen label u, charge just one to rows carrying u; other rows retain their number of incidences. This upper-bounds failed rows and uses only marginal and pair counts, subtracting the sum of all overlaps with u from the naive bound. Pick u separately for each S. A strictly positive surplus at each extreme suffices without requiring shared anchors. star_survivor and extreme_surplus formalize the counting implication with the explicit empty-row certificate as hypothesis; generating prime-factor lists is checked in Python. Among the 12 fresh first-32 extremes-only cases the corrected estimate certifies 5 and the naive estimate 0. On the analogous 13 cases in 23001..24000 it certifies 6 versus 1. No uniform bound is established. Next: reuse the R26 forest correction on each extreme, measure the remaining seven fresh misses, and identify which overlaps can be bounded in terms of the target rather than by enumerating witnesses.

## Validation and sources

Use project Lean 4.33.1 with FixedGap, NearbyCover and R25 Residual on LEAN_PATH. Run lean round28/Adjacent.lean and python round28/check.py. All eight public theorems compile with #print axioms yielding only propext, Quot.sound, and (on some statements) Classical.choice. No sorryAx or project axiom. Reused exact_cover from NearbyCover and the R27 purification argument. The Left to Solve brief, public board, fork at R27 and exact identifier search in Mathlib were checked for overlap. These are auxiliary results; no formal submission of H2.
