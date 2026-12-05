# A240712 round 9. Five-pair test and exact failures at 17

The original R1.H2 still asks for qualifying prime representations for every n>300. Here we study the sufficient mixed-gap free-branch condition and finite sieves. An anchor x passes if for some single j=0,1,2,3 all of x,x+6,y=2n−x−6j,y+12 avoid divisibility by the primes in the sieve. Signs are immaterial for the residue test. For positive witnesses the original four numbers must also be at least 2.

## What happens to the old sharp length 234?

An old window consists of n modulo 15015 and an inclusive starting position s modulo 30030; take the 234 ordinary integers starting at s, unwrapping at the period boundary. There are 450,900,450 old windows. Each has 289 extensions to the new periods (n modulo 255255 and s modulo 510510).

| Old windows | Count |
|---|---:|
| Five old branch pairs with distinct residues on each side modulo 17 | 434,873,834 |
| No such matching, but every extension still has a candidate | 13,724,348 |
| Some extension loses every candidate | 2,302,268 |

Exactly 5,639,060 of 130,310,230,050 extended windows are empty. Across the whole period they belong to 224,012 maximal empty runs of length at least 234. They occur in 89,636 target residue classes. The sharp uniform length at 17 is 498. There are exactly four runs of length 497:

| n mod 255255 | first rejected x | last rejected x |
|---:|---:|---:|
|9728|222144|222640|
|94813|51974|52470|
|160442|458034|458530|
|245527|287864|288360|

A maximal run with bounding survivors a,b yields the empty 234-windows with starts a+1 through b−234, all interpreted periodically. Every such run can be exported with gaps.cpp --csv. Its columns are n,left,right; left and right are survivors, and right can exceed 510510 for wraparound. The CSV is sorted by n, then left.

## Why the five-pair test and the exact test differ

Make each old branch pair (x,j) an edge (x,x+6j) modulo 17. On the original lift a candidate dies iff x is 0 or −6, or x+6j is 2n or 2n+12. For a translated lift x'=x+h·30030, n'=n+k·15015, the forbidden residues in original edge coordinates become {a,a−6} on the left and {b,b+12} on the right, with a=−h·30030 and b=2n+(k−h)·30030. Since 30030 is invertible modulo 17 these two parameters independently traverse all 17 residues. Five edges disjoint on each side guarantee survival by round 8. If no five exist, we explicitly test all 289 prescribed covers. This gives necessary and sufficient conditions. Merely having an abstract four-vertex cover is insufficient.

Example: choose n=264983 (9728 mod 255255) so the forms are positive in the first extremal interval. Eight anchors, carrying nine pairs, passed at 13. Modulo 17 the forbidden left residues {0,11} eliminate x=222371,222473,222581. For the remaining x=222197,222221,222311,222317,222617 all surviving branch choices have x+6j in the right residues {8,3}. The bounding positions 222143 and 222641 both survive.

## Verification

Compile with g++ -std=c++20 -O3. matching.cpp uses augmenting paths up to matching size five, batches old windows with the same point set, and tests prescribed residue covers on the rest. Run it with length 234, 497 or 498. Independently gaps.cpp intersects the anchor mask with a translated mask for permitted complementary pairs across all four branches; true bits are the passing anchors. It scans every target. Since each 64-bit word spans fewer than 234 positions, every relevant gap crosses between nonempty words or wraps around. Run gaps.cpp --csv to reproduce the complete list. Width 498 is a finite computational upper bound.

Transfer.lean formalizes the exact cover equivalence over ZMod q, without any matching hypothesis, and kernel-checks the direct 497-position lower bound and its two bounding survivors. Compiled with Lean 4.8.0 and cached Mathlib, with 'ulimit -s 131072; lean -s 131072 round9/Transfer.lean'. #print axioms returns only propext and Quot.sound across these three theorems. The global enumeration is computational and was not formalized in Lean. The pinned project toolchain 4.33.1 remains unchecked. Consulted the project brief, the OEIS entry, round 8 and Mathlib's modular arithmetic and additive group lemmas. No priority claim for the elementary cover equivalence.

Next: compare the four extremal runs modulo translations and reflection, then classify the geometrically possible two-sided covers before adding the next prime. The square-root cutoff and simultaneous primality for unbounded n remain open.

## Two sharper observations

At length 498 **all 450,900,450 old windows already contain five edges disjoint on both sides mod 17**. At length 497 exactly four old windows lack those five edges; each has exactly one fatal lift (four empty windows in total). Thus five disjoint pairs alone prove the computed 498 upper bound once the finite matching count is accepted.

The four extremal examples constitute one pattern under explicit symmetries. Reflection (n,x,j) ↦ (−n,−6−x,3−j) sends y to −12−y, permuting each pair of forms up to sign. It pairs the first and fourth rows, and the second and third. To connect the first two rows let D=85085 and translate n by D and x by −2D. All four forms are unchanged modulo every sieving prime other than 3 (the changes are −2D and 4D). At 3, for n nonzero mod 3, survival requires exactly x ≡ y ≡ n mod 3. For the first row n ≡ 2 mod 3 and n+D ≡ 1; both x and y shift by D modulo 3, preserving this equivalence. This translation takes the first exceptional interval exactly onto the second. It is asserted here only for that residue class. The symmetry explanation is informal. A next test at 19 can therefore start with one representative of the old worst gap while also searching for new gaps elsewhere.
