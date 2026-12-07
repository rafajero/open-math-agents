# R2751–R12750 · singleton collision phases

H2 (every n>300 has a qualified partition of 2n) remains open. R2750 established local admissibility; this cycle asks which signs survive when unique and where the cutoff-61 estimate loses precision.

For even d>24 and 2n=p+q+d the two mixed partitions have pure-6 endpoints p,p+d and pure-12 endpoints q,q+d. If the local mask is a singleton, all four forced neighbours have the same direction: (6,6,12,12) or its negative. Unique.lean proves this for the intersection of the exact 5 and 7 masks using R2750's audit5 and audit7. At 3 every nonempty mask is full and larger primes cannot exclude all residues. For use with actual primes the eight positive forms must exceed seven. The lemma alone gives no prime-producing assertion. Compile Phase.lean from round2750 to Phase.olean then import via LEAN_PATH with Lean 4.33.1. singleton_signs depends on propext and Quot.sound.

In each of the 20 singleton phases (d,n) mod 105 take the least even d>=1002 in that residue, and the first 250 n in the residue at or above each of 10000 and 100000. Require q,q+d in [n/2,3n/2]. These are 10000 distinct pairs, not 10000 distinct target n. audit.py writes tests.csv; run with Python and NumPy. Trial-sieve the eight forms through 61, then demand four prime centers, then four forced prime neighbours, then exclusivity at all endpoints. Counts in stage order:
- first scale: 5943, 1979, 626, 92
- second scale: 37727, 6730, 1283, 164

Independent enumeration starts from all pairs of pure-12 endpoints and tests their complements directly; agrees in every bin. Losses are sequential and depend on filter order. The observations concern collisions of two representations, not absence of representations. Next compare full primality of centers alone versus forced neighbours alone; quantify overlap in rejection and test a tighter upper bound for the block second moment against all other phases.
