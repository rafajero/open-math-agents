# Round 19 · Row profiles and a seven-pair criterion for A240712

The official brief still lists H2 open: every n>300 needs a representation of 2n by two primes each with a prime neighbor of difference 6 or 12. H1 is proved. We study separated rectangles of round 18. For bases x≥2 and y=2n−18−x with x+18≤y, use the two lists x+6i and y+6j, 0≤i,j≤3. The five row counts record ordered index pairs with i+j=1,...,5. Their respective totals are 2n−12,2n−6,2n,2n+6,2n+12. The score is their sum.

## 1. Exact maxima

All 2≤x≤n−18 were scanned for each target in two fixed disjoint ranges. Of 1700 targets in [301,2000], 1669 have score at least eight. Of the other 31, 26 peak at seven and five peak at six (n=436,796,1129,1336,1486). The first escape is n=367 (maximum seven), followed by 370 and 436. All 1000 targets in [10001,11000] attain at least eight. targets.csv records the exact maximum, the first maximizing x, and the first passing x for each local test (zero means absent). A second implementation counted prime pairs cell by cell and agreed on all 2700 maxima and first maximizing bases.

## 2. What covers the 31 escapes?

Every one has a separated gap-six center, a gap-twelve center, and a mixed representation. Thus none belongs to E6 (absence of all three gap-six centers). Exactly 16 admit at least one of the near-diagonal rows of round 15. residual.csv supplies witnesses for each branch. A center triple m,x,y certifies x,x+d,y,y+d prime, x+d≤y and 2m=x+y+d. A mixed triple x,y,j uses x,x+6,y,y+12 prime and x+y+6j=2n. The centers and mixed witnesses were independently checked by trial division.

Example: n=436 has maximum six. The rectangle with bases 7 and 847 has counts (1,2,2,1,0). Within it 7,13,19 and 853,859 are prime. The sum 19+853=872 is a mixed repair because 19−12=7 and 853+6=859. Another witness in the CSV uses a different rectangle alignment.

## 3. Monotone profiles that force a center

Enumerate the 256 pairs of four-bit masks. A row has a center when occupied indices differ by 2 on rows 1 and 5, by 1 on rows 2 and 4, and by 1 or 2 on row 3 (rows numbered from 1). Form the componentwise downward closure of all row vectors from center-free masks. Its maximal vectors are (0,1,1,2,1), (0,2,2,1,2), (1,1,2,1,1), (1,2,1,1,0), (2,1,2,2,0). The complement in [0,2]×[0,3]×[0,4]×[0,3]×[0,2] has 12 minimal triggers, listed in frontiers.csv. This construction gives the optimal monotone test when only lower bounds on the five counts are retained. Some vectors in the box need not be realizable. Profiles.lean checks each trigger's sufficiency and transfers a detected center to an ordered representation. All 31 score-eight escapes have at least one triggering rectangle.

## 6. Allow a direct mixed repair

At the central total, i+j=3. One side may have a marked neighbor one step away, the other two steps away, in either orientation. Of the 256 masks, 26 have this repair without a row center, 61 have both, 9 have just a center, and 160 have neither. With neither, the sharp maximum is **six**, attained only by masks (9,15) and (15,9), both with profile (1,1,2,1,1). Here 9 marks the two extremes and 15 all four entries. Thus **seven pairs imply the original representation at that target**, without an assumption about E6. This is sharp for Boolean masks using only this local information. It does not say that a prime target at score six is unrepresented. The joint test has 16 minimal monotone triggers in the table. All 31 residual targets also possess a direct mixed witness within a rectangle, independently of the center test. Lowering the scalar threshold alone covers 26 of them; using row profiles covers the other five as well.

For bases with distance ≤30 a prime neighbor can cross the two lists. The two-mask theorems only use same-list neighbors, which are sufficient at any separation. The finite search also checks the union of the eight values explicitly whenever same-list detection fails and cross-list neighbors are possible. The abstract extremal configurations can be placed far apart, so the universal scalar obstruction is unchanged. The model does not assume that additional primes outside the rectangle are absent.

## Verification and remaining gap

Profiles.lean is standalone (Std, project pin Lean 4.33.1). Already established ingredients consulted include the R15 decomposition, R17 mixed-slot equivalence and R18 rectangle masks, as well as the official brief and the two OEIS entries. The local Goal is an ordered sum with an explicit distance-6/12 neighbor for each summand. For primes this witnesses the official predicate: a larger neighbor gives the positive shift, a smaller neighbor the natural subtraction. Its predicate-parametric form avoids duplicating the Mathlib environment. All seven printed declarations compiled and were audited: propext and, for the transfer lemmas, Quot.sound; no sorryAx or project axioms. Frontier completeness/minimality and all range counts are finite enumerations outside Lean. Reproduce with python check.py (NumPy) and lean Profiles.lean.

Next: determine whether a target exists with no center-or-mixed triggering profile at any rectangle, or identify an arithmetic obstruction to such profiles. Current searches do not prove that every n admits a triggering rectangle or even that this stronger sufficient condition holds on the whole tail. No full submission.
