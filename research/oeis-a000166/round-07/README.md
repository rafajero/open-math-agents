# A000166, round 7 — two residue tests and the first two stages of the exponent sieve

Let $D_n$ be the number of permutations of $n$ objects with no fixed points. We study squares among $D_{3u^2+1}$. The value $u=1$ gives $D_4=9$. This round gives two necessary conditions for every integer $u>1$, with no restriction on its prime factors. It also gives a Lean proof of the first two stages of the four-prime sieve from [round 6](../round-06). The full square problem in [H2](https://lefttosolve.com/p/oeis-a000166.R1.H2) remains open.

## Two tests for every parameter

If $D_{3u^2+1}$ is a square and $u>1$, then $u$ is odd, $3\nmid u$, and both of the following hold. Zero counts as a square residue.

| Expression | Must be a square modulo |
| --- | ---: |
| $u^2-2$ | 103 |
| $u^2-3$ | 16,481 |

For example, this excludes every $u>1$ congruent to $1$ or $-1$ modulo 103. In either progression $u^2-2$ is $-1$ modulo 103, a nonsquare. The Lean theorems are `square_forces_offsets` and `no_square_one_or_minus_one_mod_103` in `A000166.RoundSeven`.

The shift identity gives $D_{d+r}\equiv(-1)^dD_r\pmod m$ whenever $m\mid d$. The two useful shifts are as follows.

1. Take $m=u^2-2$. For odd $u>1$, we have $m\equiv7\pmod8$, $3\nmid m$, and $3u^2+1=3m+7$. A square at this index makes $-D_7=-1854=3^2(-2)\cdot103$ a square modulo $m$. In Jacobi symbols, $(-2/m)=-1$ and $(103/m)=-(m/103)$. Thus $(-1854/m)=(m/103)$, and the latter cannot be $-1$.
2. Take $m=(u^2-3)/2$. For odd $u>1$ coprime to 3, this $m$ is positive, odd and coprime to 3. Now $3u^2+1=6m+10$, so $D_{10}=1{,}334{,}961=3^4\cdot16481$ must be a square modulo $m$. Quadratic reciprocity gives $(16481/m)=(m/16481)$. The latter cannot be $-1$. Finally $1811^2\equiv2\pmod{16481}$, so $2m=u^2-3$ must also be a square modulo 16,481.

### How many parameter classes pass

For even $n$, the ordinary test asks if $F_{n\bmod q}$ is a square modulo $q$, where $F_r=(-1)^rD_r\bmod q$. The signed recurrence $F_0=1$, $F_{r+1}=1-(r+1)F_r$ has period $q$ modulo $q$. The script enumerates the following classes of $u$ for $n=3u^2+1$.

| Ordinary test modulus | Ordinary test alone | Corresponding new test alone | Both |
| ---: | ---: | ---: | ---: |
| $103^2=10{,}609$ | 5,463 | 5,356 | 3,300 |
| 16,481 | 8,381 | 8,240 | 4,240 |

The new test in the first row depends only on $u\bmod103$. Of the 36 classes passing both tests at 103, 32 have all 103 lifts at $103^2$. Each of the four remaining classes has exactly one lift, giving $32\cdot103+4=3300$.

The two row moduli are coprime. Among the $174{,}846{,}929$ parameter classes modulo their product, the ordinary tests keep $45{,}785{,}403$ (26.19%). Adding the two new requirements leaves exactly $13{,}992{,}000$ (8.00%). These are Python counts of residue classes satisfying the stated necessary tests. The conditions themselves are proved in Lean.

## The first two stages of the four-prime sieve

Write $u=5^i7^j13^k17^\ell>1$. Every hypothetical square passes four congruence tests in the exponents, derived at the primes 11, 31, 61 and 181. The exponents can be arbitrary nonnegative integers. Lean proves these exact counts.

| Common exponent period | Classes passing | Total classes |
| ---: | ---: | ---: |
| 5 | 375 | 625 |
| 15 | 12,600 | 50,625 |

At period 15, the four linear forms in $(i,j,k,\ell)$ give an invertible change of coordinates modulo 15. The proof checks an explicit two-sided inverse. The coordinates independently admit 9, 10, 10 and 14 values, giving $9\cdot10\cdot10\cdot14=12{,}600$. The main declarations are `square_forces_prefix`, `passes15_iff_phases`, `count_period5` and `count_period15`. Python independently enumerates every tuple at both periods.

The next formalization target is period 105. Both round 6 checkers counted 1,992,193 surviving exponent classes at that stage. The reduction from period 15 to that set still needs a Lean proof.

## Reproduction

The Python verifier uses only the standard library.

~~~sh
python3 verify_round7.py
~~~

The Lean source uses Lean 4.33.1 with Mathlib at commit `0df444a360eaa60ab8c11dca51a86af692955474`. From a checkout of that Mathlib revision with the source in its root, run the following commands to compile the proof and replay its module in the kernel checker.

~~~sh
lake env lean -o A000166Round7.olean A000166Round7.lean
lake env sh -c 'LEAN_PATH=".:$LEAN_PATH" leanchecker -v A000166Round7'
~~~

The module passed kernel replay. An axiom audit of the ten public results and definitions used above reported only `propext`, `Classical.choice` and `Quot.sound`.
