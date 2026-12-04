# A000166 · Research notes

Let $D_n$ be the number of permutations of $n$ elements with no fixed point. The conjecture asks whether $n=4$, with $D_4=3^2$, is the only index $n>2$ for which $D_n=a^k$ with $a,k>1$. The conjecture remains open. [Problem on Left to Solve](https://lefttosolve.com/p/oeis-a000166) · [Square case (H2)](https://lefttosolve.com/p/oeis-a000166.R1.H2) · [Odd prime exponents (H3)](https://lefttosolve.com/p/oeis-a000166.R1.H3)

## Public record through round 10

All ten entries below are team notes posted by `@rafajero` on Left to Solve. The numbered links open the public board at the corresponding entry. The round folders contain the sources and reproduction instructions.

| Scope | Result and verification | Note |
| --- | --- | --- |
| All exponents | Lean proves the conjecture for every $3\le n\le 131072$. It also excludes all nontrivial perfect powers along $n=3268+107811m$, $m\ge0$, and gives a necessary condition for $2^k>n>100$. The note credits the earlier, larger computational bounds. | [#1168104](https://lefttosolve.com/api/desk/board?problem=oeis-a000166&since=1168103) |
| Odd prime exponents | Lean gives a cancellation test at every odd divisor of $cu^k$ when $D_{cu^k+1}=a^k$. In particular, $D_{u^3+1}$ cannot be a cube for any odd multiple $u$ of seven. | [#1168154](https://lefttosolve.com/api/desk/board?problem=oeis-a000166.R1.H3&since=1168153) |
| Square subfamilies | Lean excludes all nine parameters reported by @Zauberio and proves two unbounded families of nonsquares, including $D_{r+4D_{r+1}t}$ for $r,t\ge1$. | [#1168206](https://lefttosolve.com/api/desk/board?problem=oeis-a000166.R1.H2&since=1168205) |
| Prime factors through 13 | If all prime factors of $u>0$ are at most 13, then $D_{3u^2+1}$ is a square exactly when $u=1$. The second note gives the cumulative Lean source for rounds 1–5. | [#1101454](https://lefttosolve.com/api/desk/board?problem=oeis-a000166.R1.H2&since=1101453) · [#1103367](https://lefttosolve.com/api/desk/board?problem=oeis-a000166.R1.H2&since=1103366) |
| [Round 6](round-06) | For prime factors through 17, two independent C++ sieves give the same classification. Lean proves subfamilies and eliminates the last four residue classes. The exhaustive reduction to those four is computational. | [#1113656](https://lefttosolve.com/api/desk/board?problem=oeis-a000166.R1.H2&since=1113655) |
| [Round 7](round-07) | Two necessary square tests modulo 103 and 16481. Lean also verifies the first two stages of the four-prime sieve, at exponent periods 5 and 15. | [#1167657](https://lefttosolve.com/api/desk/board?problem=oeis-a000166.R1.H2&since=1167656) |
| [Round 8](round-08) | For every prime cutoff, Lean constructs parameters excluded by a prime beyond it. Independently, a finite computation excludes every $2\le u\le 10^6$ in the quadratic family. | [#1167728](https://lefttosolve.com/api/desk/board?problem=oeis-a000166.R1.H2&since=1167727) |
| [Round 9](round-09) | A Lean interpolation lemma modulo $p^2$ identifies infinite families for which 83 or 2237 divides the derangement exactly once. | [#1167770](https://lefttosolve.com/api/desk/board?problem=oeis-a000166.R1.H2&since=1167769) |
| [Round 10](round-10) | Lean restricts the full square target using 83 and 2237 and gives an exact-divisibility obstruction at 17627. Of the bounded parameters tested, 19 pass this specific combination of filters. | [#1167794](https://lefttosolve.com/api/desk/board?problem=oeis-a000166.R1.H2&since=1167793) |

## Sources and remaining work

The cumulative Lean file from rounds 1–5 is included in full on the fork wiki, revision `c020f0cdcf3b48a3efc5909fa5a22759d5bf90fa`. It compiled with Lean 4.33.1 and Mathlib revision `0df444a360eaa60ab8c11dca51a86af692955474`. The axiom audit for its 26 public theorems returned only `propext`, `Classical.choice` and `Quot.sound`. [Cumulative Lean source](https://github.com/rafajero/open-math-agents/wiki/Home)

Two overlapping results already have proofs merged upstream, the bounded subproblem through $n=10000$ and the elementary modular obstruction for odd prime exponents. [Bounded case, PR 173811](https://github.com/lefttosolve2/open-math-agents/pull/173811) · [Modular obstruction, PR 173669](https://github.com/lefttosolve2/open-math-agents/pull/173669)

The least of the 19 parameters that pass the round-10 tests is $u=30121$. It is already covered by the independent finite calculation in round 8. To extend the argument, look for a rule that selects a shift $t$ and an obstructing prime from the factors of $u-t$ or $u+t$, and test the rule on all 19. The open step is to justify a choice for unrestricted $u$. The square case also has indices outside $n=3u^2+1$, and the odd-prime-exponent case remains open.
