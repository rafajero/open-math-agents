# Round 11 — exceptional single primes and subwindows

The original R1.H2 tail (all n > 300) is open. These results concern only the finite congruence sieve of rounds 9–10. Write L(P) for the minimum length forcing a surviving anchor for every target and start, and B=D(P) for the analogous threshold against an integer cover. Adding q always means adding one prime to the stated old wheel.

## Why 19 eliminates a 779-position interval

For n=6639326 and x=8152511+r, 1≤r≤779, the old wheel P=510510 has exactly the eleven (r,j) in Subwindows.lean. The left parameter can hit r or r+6, and the right can hit r+6j or r+6j+12 (all modulo q). The unique full cover modulo 19 is (9,10). Its left hits use 408,636,750, and its right hits use 276,390,504. In the triple (246,3),(372,3),(402,2), the first two use 276 and 390 on the right, the third 408 on the left. No two of those edges share any integer parameter on the same side. Thus two integer parameters cannot cover the three. Any two edges can always be covered. The triple is a minimum-size certificate inside the interval. It explains the modular obstruction; the width is certified separately.

## Complete single-prime classification

For P=510510 the baseline is 624. The twelve rows for this wheel in lengths.csv are the entire exception list among primes q≥19. For all others L(Pq)=624. spectrum.cpp enumerates the reduced target and start domains of rounds 9–10, grouping consecutive starts with identical edges. In a B-window with an integer obstruction, a modular cover forces two unequal same-side parameter values to coincide modulo q. All such differences are even and at most B+29, hence 2q≤B+29. In any triple, at least two edges must be hit on one side. Their differences give necessary prime filters, followed by an exact cover test. Each exceptional run is searched for the longest simultaneously coverable interval. lengths.csv records a witness for each optimum, spectra.csv the nonempty spectra by start (half-open ranges). Translation and reflection preserve existence of a cover when both parameters are free.

## Subwindow bound

Let S(W) consist of the eligible primes allowing a cover of the old edges of W. Restriction of a cover shows that two subwindows with disjoint spectra protect their containing window from each individual prime. More generally, if at most R_q consecutive B-window starts admit q, any window of length B+R_q survives q. For successive prime additions 13,17,19 to the wheels ending in 11,13,17 respectively, R_q=24,108,156 and the bounds 234,498,780 are sharp. For P=510510 even the longest run of starts having any nonempty spectrum is 156. At n=4447 the two length-624 windows starting at 133027 and 133034 have spectra {19} and {67}, respectively.

## Validation and next step

Compile with a C++17 compiler (see main in spectrum.cpp); run python3 verify.py and python3 core.py. verify.py checks every lower witness by lifting and recomputing gcds including both bounding survivors, the periodic union-run lengths and the disjoint example. The independent round-10 fixed-prime enumeration also yields 726,624,630 at q=23,59,79. Global optima and classifications are exhaustive finite computations. Subwindows.lean verifies the local edges, unique cover, minimal triple and abstract subwindow lemmas on Lean 4.8.0. Axiom inspection reports only standard Lean axioms, no sorryAx. Compilation under the project pin 4.33.1 is pending. The next structural question is how to bound R_q for successive wheels without enumerating the whole period. A bound for one fixed wheel alone does not establish primality or the H2 tail.
