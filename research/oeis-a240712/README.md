# OEIS A240712, round 1 — fixed gap 6

Target: every 2n, n > 4, is a sum of two primes each having a prime neighbour at distance 6 or 12. The merged R1.H1 covers n ≤ 300. R1.H2 is open.

Let B = {p prime : p+6 is prime} (OEIS A023201). The endpoints of gap-six pairs are B ∪ (B+6). Hence 2n has a representation using only gap-six endpoints iff one of 2n, 2n−6, 2n−12 belongs to B+B. Negative targets are empty. Commutativity permits ordering the summands. This is an equivalence for the restricted problem and a sufficient condition for A240712. The sumset identity is elementary.

FixedGap.lean proves the identity for any predicate excluding zero and any natural gap, explicitly handling truncated subtraction. Local kernel check: Lean 4.8.0, axioms of three_targets: propext, Classical.choice, Quot.sound. Project toolchain 4.33.1 validation pending. No claim of a formal proof of the prime conjecture.

verify.py (Python + NumPy) sieves through 2,000,006 and exhausts all possible smaller summands for unresolved targets. On 5 ≤ n ≤ 1,000,000 there are exactly 26 exceptions for 2n in B+B, largest n=4003, and zero after allowing all three translates. At n=4003, 8000=73+7927 yields 8006=79+7927 with neighbours 73 and 7933. Computational evidence only.

Prior work consulted: project agent brief, merged statement and R1 status, OEIS A240712, A023201, A240713 and A240714, Mathlib pointwise set distribution over union. The brief reports exact-predicate testing to 10^9 and a counterexample to the positive-shift-only approach. Our test restricts to gap six in either direction. We make no priority claim.

Remaining obstacle: exclude simultaneous misses at n,n−3,n−6 for arbitrarily large n, or exploit gap twelve where this fails. For the original target another sufficient condition on the open tail is the conjectured positivity of A240713 there: two Goldbach decompositions with smaller summands separated by 6 or 12 also have their larger summands separated by that distance. This links two open problems; it does not prove either.
