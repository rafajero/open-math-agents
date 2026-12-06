# R22 · Modulo-five failure chains

The official A240712.R1.H2 tail asks for a qualified partition of 2n for every n>300. The current brief lists H1 proved and H2 open. Consulted the public brief, the two OEIS entries, and reused R19's profiles, R20's overlap criteria and R21's local labels/Lean module. The only new Lean import is Chains. No new Mathlib dependencies or full clone.

## Step 1. Exact modulo-five maxima

Augment the synchronous three-bit overlap state j from R21 by x mod 5, encoded as 64*(x mod 5)+j. Fix r=n mod 5. On a four-slot failure transition allow a mark only when x+6i != 0 mod 5 on the left, or 2n−x−6i != 0 mod 5 on the right, respectively. Advance the phase by one. All actual prime masks for separated rectangles starting at x>=6 obey these constraints. Starts x=2,3,4 also have no entry equal to 5 for n>300; the finite scan conservatively uses x>=6 for this test. For x=5, discard the first window or apply the R21 unrestricted bound of 6 to its failure score, then apply the modular bound to the remaining chain. For a singleton at x=5 just use 6.

| r | failure edges | sharp cycle mean a/b | finite correction C in bS≤aL+C | attaining period |
|---|---:|---:|---:|---:|
|0|366|17/5|13|10|
|1|356|37/10|27|10|
|2|343|17/5|20|10|
|3|343|17/5|20|10|
|4|356|37/10|27|10|

mod5.py computes nonnegative potentials by integer relaxation at candidate rational slopes. Each upper bound is certified by b*w+p(start) ≤ a+p(end) on every allowed failure edge and 0≤p≤C. For each target phase a tight closed walk attains the stated mean, giving maxima over all cycles including repeated walks. Thus every R21 cycle at mean 14/3 is excluded from indefinite repetition in this model. certificates.json records potentials and matching cycles. Finite bounds refer to chains of L consecutive separated rectangles for one common target with total five-diagonal score S. Finite correction is the maximum of the computed potentials. The optimal cycle need not occur for prime inputs.

## Step 2. Arithmetic target

See criterion.md for the precise sufficient inequality on composite survivors. Local admissibility, a positive population surviving a finite sieve, or an upper bound on failure scores alone does not give uniform occurrence.

## Step 3. Exact finite comparison for 301≤n≤11000

Reproduce all 10700 rows via python3 round22/scan.py (NumPy, outputs scan.csv). For each x=2,...,n−18, the baseline is R19's 16 monotone individual profile triggers. Each other test counts a starting base once, regardless of the number of possible chain ends. Triples use the five R21 sufficient tests. Chain tests include length one. To check all lengths, for each residue x mod 6 compute prefix sums of b*score−a and compare each starting prefix to the maximum later prefix. Extra means that the individual criterion failed at the same starting base; a later window in that chain may pass the individual criterion.

| n | baseline | 5+5 | triple | R21 chain | mod-5 chain |
|---|---:|---:|---:|---:|---:|
|2014|19|15 (+5)|8 (+2)|14 (+7)|31 (+22)|
|2284|19|12 (+6)|10 (+7)|19 (+14)|35 (+29)|
| all, base totals |896169|481565 (+99306)|322334 (+111297)|711669 (+314307)|1338054 (+864784)|

All five tests cover every target individually. Across the four nonbaseline tests the minimum number of passing starts over all targets is respectively 3,1,1,5. The mod-5 test supplies at least one extra start for every target. This is a finite comparison on all targets in that range, not an enumeration of members of global E6.

## Step 4. Exact disjoint support packing

Among the 19 R19 passing bases at each weak target, choose at most one certificate per base and forbid any shared prime. packing.py enumerates every minimal choice, then solves the finite packing problem by memoized exhaustive recursion (skip base or choose one compatible option). packings.json lists the individual primes in all supports and a maximizing selection. With every prime in a window charged against it, maxima are 9 and 12 for n=2014 and 2284 respectively. Charging only an inclusion-minimal support forcing the R19 profile gives the same maxima. Charging only the primes of an actual qualified partition and its two neighbors within the window gives 10 and 12. Disjointness is a combinatorial fact; no probabilistic independence assumption was used. For example 3169 is indispensable to the profile certificate at three bases for 2014, whereas at 2284 no prime is indispensable at more than two bases.

## Step 5. Formal certificate

Use Lean 4.33.1. Compile Profiles.lean (R19) and Chains.lean (R21) to Profiles.olean and Chains.olean in a shared LEAN_PATH, then compile ModFive.lean. The phase, edge, walk and cycle results refer to the failure model above. The arithmetic realization implication uses the R21 faithful and win_goal lemmas and the fact that a prime exceeding five cannot be divisible by five. The next arithmetic task is to bound the count of spoiled pair occurrences from criterion.md on at least one chain per residual target. H2 remains open.

Validation: the eight printed theorems compiled with Lean 4.33.1 and used only propext, Classical.choice and Quot.sound. The small-cycle witnesses each used only propext. A direct prefix scan on sampled starts in six targets agreed with the suffix-maximum method. The detailed per-target CSV is regenerated by scan.py.
