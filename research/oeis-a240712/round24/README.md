# R24 · Finite rational anchors and square-root blocks

## 1. Obstruction (informal proof)

Clear all denominators with a common D>0. For n=Dk, write each anchor as a*k+c, with 0≤a≤D and c an integer. With a fixed bound on window length the entire catalogue of right slots is finite: each has form f_j(k)=(2D−a)k−c−6i with fixed i. Every slope is positive. Pick h so large that all f_j(h)≥2, and let M be the product of these values. For every t≥1, f_j(h+tM)=f_j(h)+(2D−a)tM is strictly larger than f_j(h) and divisible by it. Thus all right entries simultaneously have proper divisors on n=D(h+tM). This elementary progression avoids a separate CRT construction. This only rules out this finite catalogue with bounded offsets/lengths; it does not place the constructed n in E6.

## 2. Frozen comparison

Partition the allowed starts 6,...,n−18 into contiguous blocks of width floor(sqrt(n)), starting at 6, with a possibly shorter last block. Assign a chain to the block of its start; later windows may cross a block boundary but must all obey global separation. Use exactly R23's z=17, lengths 1..4, rank bD−aL−C, ties shorter then leftmost. Select one per nonempty block. This convention retains the global R23 winner in its own block, guaranteeing no regressions under the same debit.

## 3. The old obstruction

On the R23 progression n=510566/2+t·510566!, t≥1, w=floor(sqrt(n))>510563 and 6+2w≤n−18. The complete block starting at 6+w exists; every selected right offset in it is at least 6+w>510563. Thus this block escapes the entire previously certified interval of offsets. This argument alone establishes no prime occurrence.

## 4. Frozen finite comparison

Compile scan.cpp with g++ -O3 -std=c++20 and redirect its stdout to results.csv. Across the original 10,698 holdouts, corrected-debit successes rise from 5,396 to 10,698; both training targets also pass both tests. The old per-target margins matched every R23 holdout record. Across the fresh 11,000 targets 11001..22000, the single selector passes 3,962 and the block family passes 11,000. No regressions. Scanning from the smallest block, median first successful block is 1 on old holdouts and 2 in the fresh range; maxima are 43 and 119. The experiment checks all blocks to record extrema (17–106 and 105–149 blocks per target respectively). Overall 21,700/21,700, using the corrected rather than exact debit. Two targets attain minimum best margin zero.

## 5. Aggregate bound and its falsification as a uniform route

For each block use the R23 corrected residue debit: remove the union for first offending primes q=19..31 and count incidences for the remaining q>31 up to sqrt(2n) only among the remaining occurrences (repetitions by window preserved). Sum D−corrected debit−need across all selected blocks. This gives a computable lower bound for the sum of true margins; nonnegative suffices for a good block. Only 293 of the 10,700 old targets and none of 11,000 new targets pass. Even charging just once at the first bad divisor, the exact sum is nonnegative for only 309 old targets and none in the new range. Even the weaker sufficient integer threshold sum > −number of blocks never holds in the fresh range: max(exact sum + number of blocks) = −301. Therefore even a perfect estimate of the unweighted total cannot make this particular sufficient condition uniform. No universal bound for the best block.

## 6. A240713 and mixed fallback

Independent Python enumeration weak.py agrees with both minimum-margin cases. Exactly two blocks certify each target with best margin zero. At n=1486 the only distinct R21 mixed support lies outside every individual selected chain; all eight distinct six-center supports are each contained in some selected chain. At n=13204, two of four mixed supports and five of eighteen six-center supports occur inside selected chains. Inside means all witness primes lie in the marks of one chain. Six-centers were checked with separated gap-six pairs and the three target shifts. Both targets are outside global E6. Per-target total corrected margins are −266 and −1684.

## 7. Formalization and gap

In Catalog.lean, catalog constructs one common positive period for any finite list of positive-slope natural affine forms with signed offsets encoded by addition and subtraction. rational_slot verifies the rational-floor identity after clearing denominators. The finite list of slots in step 1 instantiates those lemmas. aggregate_goal connects a nonnegative sum of signed block margins to the R23 conditional sieve_goal. Its assumptions include sound chains and valid occurrence inventories. Checked in Lean 4.33.1 using R23 SieveBridge.olean (and its R19/R21/R22 dependencies) on LEAN_PATH. The printed axioms are propext and Quot.sound, with Classical.choice in the representation transfer. Consulted the official brief, OEIS entries and the R17/R23 bounded-anchor results; reuses R23 and its existing Std dependencies. H2 remains open. Next: test whether a small subfamily ranked using sieve data alone can retain rare good blocks in the weakest targets; pursue a bound for the upper tail of margins rather than the total over all blocks.
