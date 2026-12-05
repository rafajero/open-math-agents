# A240712 round 5 — joint sieving of the four mixed bases

Write t=2n. Branch j, for j=0,1,2,3, uses the base t-6j (the adjacent-total test U=t+6-6j from round 4). The anchor is the lower endpoint x of the gap-6 pair; the other lower endpoint is y=t-6j-x. An actual witness requires x,x+6,y,y+12 all prime, with natural positive endpoints. It gives a representation at t by selecting the appropriate two endpoints.

## Modulo 5
For n=3 mod 5, excluding values divisible by 5 as in a sieve, the allowed residues of x are {2}, {1,3}, {2,3}, {1,2} at j=0,1,2,3, respectively. Their union is {1,2,3}. Anchor x=2 mod 5 passes j=0,2,3 simultaneously. A sieve may discard a genuine small prime equal to its modulus; the true-prime upper bound below includes that case.

## What Lean proves
For every n and any finite set S of primes, there is a common nonnegative x below the product of S avoiding divisibility of all four forms for each of three selected branches at once. Always take j=0 and 3. The middle index is j=2 when 2n mod 5 is 1 or 2, and j=1 otherwise. The three branches do not depend on S. For primes >=11, all four branches together exclude at most eight residues. The proof checks 2,3,5,7 exactly and uses the Chinese remainder theorem for a single simultaneous x. The bound by the modulus product does not put x in the required interval for an arbitrary S,n, and avoiding finitely many divisors does not imply primality.

All four branches with a common x are impossible even for actual primes. Their complementary values would include a,a+6,a+12,a+18,a+24,a+30 for a=t-18-x. If a>5, one of the first five is a composite multiple of 5. For a=2,3,5 the progression contains 8,9,35 respectively. The upper bound three is attained by true primes at n=18 (t=36), x=7, for j=0,2,3. This does not assert three true branches at every n; A240712 needs only one, and different branches may use different anchors.

## Finite measurement
compare.py is an exact NumPy Eratosthenes sieve. For each base s, measure the least value of min(x,y) over x+y=s with x,x+6,y,y+12 prime. A branch with s<10 is unavailable. Compare the base t with the minimum across all four bases. This measures lower endpoints, before shifts are applied to reach the target.

- Over 5<=n<=10,000,000: improvement at 8,367,441 of 9,999,996 indices. The maximum least endpoint changes from 29,599 (n=5,614,783) to 4,957 (n=9,745,441).
- For n=3 mod 5: improvement at 1,751,403 of 1,999,999 indices. The worst value falls from 29,599 to 4,153.
- At the previous record n=5,614,783 the four individual minima are 29,599, 1,753, 1,471 and 877.

## Verification and scope
The current A240712 and A240713 R1.H2 steps are open. Compared the round 4 fork record, both official briefs, OEIS A240712/A240713, Mathlib's Nat.chineseRemainderOfFinset and the classical prime progression observation (https://mathworld.wolfram.com/SexyPrimes.html). No priority claim for the classical arithmetic facts. JointSieve.lean built with the existing Lean 4.8.0 / Mathlib environment. Audited finite_sieve, four_impossible, no_four_prime_bases and three_prime_bases_at_36: only propext, Classical.choice, Quot.sound; no sorryAx. Validation on project version 4.33.1 is pending. Next target: obtain a short-interval bound on the least surviving anchor as a function of the sieve cutoff, so it lies within the true representation interval; eventual primality remains a separate obstacle.
