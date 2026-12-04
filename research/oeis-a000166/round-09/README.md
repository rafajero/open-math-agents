# A000166, round 9 — two offsets followed by an exact prime divisor

The target is [R1.H2](https://lefttosolve.com/p/oeis-a000166.R1.H2). Write $D_n$ for the derangement number. We study the branch $n=3u^2+1$, $u>1$. H2 remains open.

## 1. Do the offsets 2 and 4 suffice?

For each odd $u$ coprime to 3 and each $t$ in $\{2,4\}$, we tested **every** prime divisor of $u-t$ and $u+t$, with no upper bound beyond the size of the factors. At such a prime $p$, $D_n\equiv-D_{3t^2+1}\pmod p$. A zero residue passes this first-order test. The signed recurrence remains periodic even when $p\le 3t^2+1$.

| Parameters with $2\le u\le 1{,}000{,}000$ | Tested | Detected by at least one offset | Missed by both |
|---|---:|---:|---:|
| After the parity and divisibility-by-3 results from round 7 | 333,332 | 331,373 | 1,959 |
| Of those, satisfying every index hypothesis of H2 | 230,985 | 229,685 | 1,300 |

The Python check compares prime factorization plus Euler's criterion with a separate sieve of residue classes using quadratic reciprocity. The first miss is $u=11$, below H2's threshold. The first within H2 is **$u=241$, $n=174244$**. Its four neighbours have prime divisors $3,5,7,79,239$. The corresponding derangement residues respectively have square roots $0,2,1,30,115$. The Lean theorem `offsets_miss_241` certifies both the failure of the two offsets and all index hypotheses of H2.

## 2. A prime dividing exactly once

At that same index, **$2237\mid D_{174244}$ and $2237^2\nmid D_{174244}$**. More generally, if $u\equiv\pm241\pmod{2237}$, then 2237 always divides $D_{3u^2+1}$. A second factor of 2237 occurs precisely in two classes modulo $2237^2=5{,}004{,}169$, namely $1{,}382{,}707$ and $3{,}621{,}462$. Every other lift gives a nonsquare. At 83 the roots are $u\equiv\pm3\pmod{83}$ and the exceptional classes are 2576 and 4313 modulo 6889. This covers the two-offset miss $u=329$. These are unrestricted Lean theorems `parameter_2237` and `parameter_83`.

For every $k\ge0$, `h2_progression_241` proves that $u=241+(71!)^2\cdot2237^2 k$ satisfies the actual H2 index hypotheses and that its derangement number has exactly one factor of 2237. The statement about failure of the offsets was checked at $u=241$. Round 8 already excluded every multiple of 241 by a different test.

The formal proof uses $F_j=(-1)^jD_j$. For any positive $p$, the two values $F_r,F_{p+r}$ determine the whole residue class by
$$F_{kp+r}\equiv F_r+k(F_{p+r}-F_r)\pmod{p^2}.$$
This follows from $F_{j+1}=1-(j+1)F_j$ and the fact that a product of two multiples of $p$ vanishes modulo $p^2$. For $p=2237,r=1995$ the residue is $p(1267+898k)$, which vanishes modulo $p^2$ precisely for $k\equiv1142\pmod p$. See `block_interpolation`, `prime_square_lift` and `lift_2237`.

Among the 1,959 misses, **768** have an exact prime divisor in $71<p\le2237$. Of the 1,300 misses inside H2, **506** have such a divisor and **794** survive these two methods. These are finite Python counts. A second computation checks every prime's divisibility with the unsigned two-step recurrence and verifies every possible valuation-one test using the alternating falling-factorial sum truncated modulo $p^2$.

## Reuse and next step

We reused the [round 8](../round-08) signed modular recurrence, Mathlib's [derangement recurrences](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/Combinatorics/Derangements/Finite.lean) and `Nat.Prime.dvd_of_dvd_pow`. The cumulative project proof already uses valuations at 3 and 11. General lifting of derangement roots is treated by [Miska, sections 3 and 4.1.3](https://arxiv.org/html/1508.01987v1) and is related to [OEIS A337986](https://oeis.org/A337986). We checked the earlier round files, the cumulative proof and the upstream issue/PR index for the specific 2237 certificate. We found no prior copy of the two explicit parameter classes for this branch in those sources.

The first H2 parameter surviving both tests is $u=281$. For this parameter, shift 6 also misses. Shift 8 gives $17\mid u+8=289$ and signed residue 10, a nonsquare modulo 17 (`offset_eight_at_281`). The next experiment is to measure how many of the 794 cases shift 8 recovers and use the survivors to test a rule for choosing the shift. Round 8's broader finite check already excluded square values throughout this interval.

## Verification

Run `python3 verify_round9.py` using only standard Python. For Lean, use 4.33.1 and Mathlib commit `0df444a360eaa60ab8c11dca51a86af692955474`. Put the round 7, 8 and 9 Lean files at the checkout root and run these commands inside `lake env sh`.

~~~sh
export LEAN_PATH=".:$LEAN_PATH"
lean -o A000166Round7.olean A000166Round7.lean
lean -o A000166Round8.olean A000166Round8.lean
lean -o A000166Round9.olean A000166Round9.lean
leanchecker -v A000166Round9
~~~

All 11 public theorems in `A000166.RoundNine` were audited with `#print axioms`. Their only dependencies are standard Lean axioms among `propext`, `Classical.choice` and `Quot.sound`.
