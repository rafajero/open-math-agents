# A000166, round 6 — squares at 17-smooth parameters

Let $D_n$ count the permutations of $n$ objects with no fixed points. If $u$ is a positive integer and every prime divisor of $u$ is at most 17, then $D_{3u^2+1}$ is a square exactly when $u=1$. The exception is $D_4=9$. Hence every other square in the branch $n-1=3u^2$ requires a prime divisor of $u$ at least 19.

This is a partial result on step H2. The preceding round established the conclusion through 13 in Lean. The four-exponent reduction through 17 now has an exhaustive finite computational proof. The independent Lean results and the remaining formalization step are specified below. [Left to Solve problem](https://lefttosolve.com/p/oeis-a000166.R1.H2) · [Preceding Lean proof](https://github.com/rafajero/open-math-agents/wiki/Home) · [Earlier team note](https://lefttosolve.com/api/desk/board?problem=oeis-a000166.R1.H2&since=1101453)

## Why the sieve covers every exponent

1. Suppose $u>1$ and $D_n$ is a square, where $n=3u^2+1$. The earlier proof excludes $2,3,11$ as divisors of $u$. Under the prime bound 17, factorization therefore gives $u=5^i7^j13^k17^l$ for four arbitrary nonnegative exponents. Write $X=u^2$, so $n=3X+1$ is even and greater than 5.
2. For an odd prime $q$, put $F_r=(-1)^rD_r$ modulo $q$. The recurrence $F_0=1$, $F_{r+1}=1-(r+1)F_r$ gives $F_q=1$ and $F_{r+q}=F_r$. A square $D_n$ therefore requires $F_{n\bmod q}$ to be a square modulo $q$, including zero.
3. There is a further necessary condition at 11. For $m=n-5$, which is positive and odd, the same signed periodicity modulo $m$ gives $D_n\equiv-44\pmod m$. A square modulo $m$ cannot have Jacobi symbol $-1$. Quadratic reciprocity gives $(-44/m)=(m/11)$, in Jacobi symbol notation. Thus $n-5$ must be zero or a square modulo 11. This is where the assumption $u>1$ enters. The value $u=1$ was evaluated separately.
4. At exponent period $M$, a class $c=(i,j,k,l)\bmod M$ determines exactly one multiplicative coset of $H_M=\langle25^M,49^M,169^M,289^M\rangle$ modulo each test prime. The coset contains every possible $X=25^i49^j169^k289^l$ from that class. A class is discarded only when one prime rules out its entire coset. Passing tests for different primes is only a necessary condition, which is sufficient for the exclusion. On replacing $M$ by $tM$, testing all $t^4$ children covers every lift of each surviving class.
5. Starting at period 1 and applying these tests leaves zero classes at period 332640. Every exponent tuple has a residue at each of these periods, regardless of its size.

| Common period | Surviving exponent classes |
| ---: | ---: |
| 5 | 375 |
| 15 | 12,600 |
| 105 | 1,992,193 |
| 210 | 4,648,814 |
| 420 | 11,184,974 |
| 1,260 | 7,964,709 |
| 2,520 | 3,611,075 |
| 5,040 | 3,719,309 |
| 55,440 | 9,486 |
| 166,320 | 4 |
| 332,640 | 0 |

The counts can increase between rows because each surviving parent splits into several classes at the finer period.

## Independent checks

- `verify_17_smooth.cpp` constructs the multiplicative cosets explicitly, enumerates lifted tuples depth first, and computes ordinary derangements by $D_{r+2}=(r+1)(D_{r+1}+D_r)$. Its list contains 155 primes, the largest being 47521.
- `verify_17_smooth_logs.cpp` constructs discrete logarithms, projects allowed logarithms modulo the greatest common divisor of the group order and the exponent period, and enumerates all survivors breadth first. It selects its prime pool arithmetically from primes up to 50000 and computes signed derangements by the one-step recurrence. Both programs reproduce every count and the same four penultimate classes.
- `A000166Round6.lean` proves the result for $u=17^{1+166320s}5^i7^j13^k$ for all natural $i,j,k,s$. In particular, it proves the case of exactly one factor of 17. The public declarations are `A000166.RoundSix.no_square_seventeen_progression` and `A000166.RoundSix.no_square_seventeen_times_five_seven_thirteen`.
- `A000166FourPrimeResidues.lean` gives a separate modular obstruction for each of the four classes at period 166320. Its public theorem is `A000166.FourPrimeResidues.no_square_in_terminal_classes`. In each row below the four bases raised to 166320 are 1 modulo $q$. The index residue and the nonsquare value therefore hold for the whole class.

| $(i,j,k,l)$ modulo 166320 | $q$ | $n\bmod q$ | $F_{n\bmod q}\bmod q$ |
| --- | ---: | ---: | ---: |
| (116782, 64742, 138866, 144544) | 66529 | 4741 | 23850 |
| (41892, 104173, 123335, 25565) | 55441 | 33943 | 8286 |
| (27893, 36182, 46519, 33358) | 66529 | 37689 | 48445 |
| (73704, 129554, 48593, 145698) | 332641 | 238636 | 135699 |

The remaining Lean task is to prove that any candidate from the four-exponent family must lie in these four classes. The C++ checkers establish that exhaustive reduction. The fixed congruence class of exponents of 17 already has a complete, separate Lean proof.

## Reproducing the computations

A C++20 compiler suffices for both exact verifiers. Each prints the survivor counts to standard output and the four penultimate tuples to standard error. The coset program uses less memory.

```sh
c++ -std=c++20 -O3 verify_17_smooth.cpp -o verify_cosets
./verify_cosets
c++ -std=c++20 -O3 verify_17_smooth_logs.cpp -o verify_logs
./verify_logs
```

Both Lean sources stand alone in a Lean 4.33.1 Mathlib project pinned to `0df444a360eaa60ab8c11dca51a86af692955474`. From the directory containing the sources, with that project active, run each command separately.

```sh
lake env lean A000166Round6.lean
lake env lean A000166FourPrimeResidues.lean
```

The proofs were also replayed with `leanchecker`. The axiom audit of all three public theorems reports only `propext`, `Classical.choice`, and `Quot.sound`.
