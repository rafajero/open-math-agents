# R29 — Per-target sieve for the five adjacent A240712 base sums

**Target.** The unbounded A240712 assertion H2 remains open. By R25 it suffices to cover residual indices E* with mixed gap-6/gap-12 pairs. For adjacent indices n,n+3 write T=2n and L=T−18. R28 showed that both mixed targets exist iff there is a common base sum L+6,L+12,L+18, or both L and L+24. A base is an ordered choice of starts a,b with a+b=S and a,a+6,b,b+12 prime. No adjacent-residual existence assumption enters the finite checks below.

## The ten failed margins

R28 used the first 32 lower gap-6 bases, with a common catalogue across the five sums. At each outer sum, screen b,b+12 at 17, then give each anchor one label for each prime divisor up to the square root of the relevant partner. Labels for b+12 are negative. A failed row can have multiple labels. In the star bound only intersections with one root reduce the charge. Starting at n=24836, lower S=49654 has nine rough rows, twelve incidences, and independent multiple-hit rows a=5 (131,−53), 47 (113,−29,−59), 83 (19,−179). The best star saves two of four excess charges. A forest saves all four. The raw, star and forest margins are −3,−1,+1. The surviving base is a=107,b=49547. The upper S=49678 already had two surviving bases, 131 and 227.

|n|star lower/upper|forest lower/upper|
|---:|---:|---:|
|24022|0 / 0|1 / 1|
|24736|1 / −1|1 / 1|
|24754|1 / 0|1 / 1|
|24796|−1 / 0|2 / 1|
|24836|−1 / 2|1 / 2|
|24961|−1 / 0|1 / 1|
|24968|2 / 0|2 / 1|

anchors.csv lists every screened anchor, side-labelled divisor and credited forest edge on each extremes-only row. extremes.csv records both margins in all 31 cases. The numerical forest is R26's maximum-weight spanning forest with globally sorted labels. The induced subforest charges each failed row once per connected component. Agreement with the exact number of good anchors occurs when every nonempty row is connected; the script checks the identity for each tested outer sum. two_forests combines R26's formally proved survivor criterion with R28.

## Conditional validation

All seven formerly missed pairs were recovered, so we froze the rule, retained the 32 bases and took 25001..26000 without a pivot. On the first range 24001..25000 the raw/star/forest methods certify both extremes on 0/5/12 of 12 extremes-only cases. On the new range they certify 5/9/19 of 19. The forest margin equals the exact count at each of the 62 individual extreme sums across the two experiments. The new range has 925 common, 19 extremes only, 16 lower only, 15 upper only and 25 neither. Every tested n and n+3 has a nearby gap-6 center at its index or a shift by 3 (A240713 geometry). All are outside E*.

## An exact arithmetic criterion with variable anchors

At a base sum S take all gap-6 prime starts a≤S−2 (or restrict the list for a sufficient criterion). Let b=S−a. Retain starts for which b,b+12 have no proper divisor in [2,y], admitting small primes themselves. Write N for their count, U and V for the numbers of starts with a composite first or second partner, and D for the number with both partners composite. The exact number of usable anchors is N−U−V+D. The unbounded question for adjacent residual targets becomes strict positivity on at least one of the three common sums or on both extremes. Lean proves this equivalence for the full pool with the elementary divisor definition of prime; the inventory identity works at any cutoff.

**Making the counts accessible by congruences.** Choose y≥12 with (y+1)^3 larger than the maximum partner. For each screened composite x, there is exactly one divisor r>1 with r²≤x and r|x, and it is prime. For distinct candidate primes r<s, their product divides x, and s²≤x forces a third factor >1. All three exceed y, a contradiction. A composite candidate divisor itself also supplies a smaller trial divisor. The Lean proof covers arbitrary integer trial divisors, not just primes.

Consequently U and V can be summed over individual trial primes without repeated charges on the same side. In D, each double hit has a unique ordered pair of distinct primes r,s; a shared prime would divide 12. It occupies the two congruences a≡S mod r and a≡S+12 mod s with bounds r²≤S−a and s²≤S+12−a. By CRT these describe one class modulo rs, subject to those bounds and the initial pool. Summing only part of D gives a rigorous lower bound. Congruences determine the classes; how many simultaneous prime starts a,a+6 actually occupy these classes is the arithmetic input still needed for uniform positivity. Simply enumerating incidences at every target does not supply that proof. Isolated residual indices are a separate branch.

On 25001..26000 set y=floor(cuberoot(2n+18)) and compare D=0, credit only r,s≤2y, and all double hits. With the first 32 anchors, the three rules certify **894,896,944** of 1000 target pairs. With the R28 adaptive pool (up to floor(sqrt(n)) anchors eligible in at least one cutoff-17 alignment), all three certify 1000 pairs. The exact rule finds all five base sums positive in all 1000 adaptive cases. cube.csv also gives individual line totals out of 5000. Direct prime flags verify all counts; for four sample n, a separate left-residue implementation verifies every eligible anchor on all five sums. The two catalogues have different budgets.

## Reuse, validation and next question

The live brief and board, four open fork-upstream proof PR candidates (all A240712 paths H1), prior research R25–28, and Mathlib prime divisor criteria (Nat.prime_def_lt, Nat.prime_def_le_sqrt) were consulted. No upstream H2 proof was identified. With the existing Lean 4.33.1 cache containing R2 FixedGap/NearbyCover and R25 Residual, compile R26 Forest and R28 Adjacent into LEAN_PATH, then run lean round29/PairSieve.lean. Nine public auxiliary declarations were kernel-checked with #print axioms: only propext, Classical.choice, Quot.sound. PrimeD is the elementary proper-divisor predicate; no formal translation to the OMA target or H2 submission is claimed. Replay the data with python round29/check.py from the research directory, keeping the sibling R26 script available. No third-party Python dependencies.

Next: on the 48 ordinary fixed-catalogue target pairs missed by the short overlap credit but covered by the exact criterion, isolate the indispensable large-prime CRT classes. Then test which contributions have a lower bound on the variable prime-start pool that depends on n without enumerating all witnesses. A proof needs pointwise control for residual n.
