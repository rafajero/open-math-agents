# A000166, round 10 — modular obstructions to square derangements

Write $D_n$ for the number of derangements of $n$ objects and $F_n=(-1)^nD_n$. The target is the full [R1.H2 square case](https://lefttosolve.com/p/oeis-a000166.R1.H2). It remains open. The finite experiment concerns the auxiliary branch $n=3u^2+1$ with $2\le u\le10^6$, $u$ odd and coprime to 3, subject to every H2 index hypothesis.

| Requested step | Finite test | Entering | Newly excluded | Remaining |
|---|---|---:|---:|---:|
| 1 | Prime factors of $u-8$ and $u+8$ | 794 | 700 | 94 |
| 3 | Square residues modulo $83^2$ and $2237^2$ | 94 | 67 | 27 |
| 2 | A prime dividing $D_n$ exactly once, $2237<p\le17627$ | 27 | 8 | 19 |

These counts measure the coverage of these particular tests. Round 8's broader finite search already excluded squares on this bounded interval. The unrestricted reductions below continue to apply past the bound.

## 1. Shift eight

The starting 794 are the [round 9](../round-09) parameters that pass the offsets 2 and 4 and the exact-prime scan through 2237. For $p\mid u\pm8$, $n\equiv193\pmod p$. The signed recurrence gives $D_n\equiv-D_{193}\pmod p$. Factorization and Euler's criterion agree with a separate sieve using the Jacobi symbol. Of the 700 detections, 181 come only from $u-8$, 167 only from $u+8$, and 352 from both. The least remaining parameter is $u=1091$.

## 3. A reduction valid for the full H2

In [A000166Round10H2.lean](A000166Round10H2.lean), `square_forces_residual` proves that for any even $n$ with square $D_n$, both $F_{n\bmod83}$ and $F_{n\bmod2237}$ are squares in their respective prime fields. Whenever $n\equiv r\pmod p$ in the following table, a square also requires $n\equiv e\pmod {p^2}$.

| $p$ | $r$ | $e$ |
|---:|---:|---:|
| 83 | 1 | 1 |
| 83 | 28 | 5,008 |
| 2,237 | 1 | 1 |
| 2,237 | 20 | 2,948,386 |
| 2,237 | 1,995 | 2,556,649 |

The Lean theorem `h2_iff_residual` proves equivalence with the original H2 restricted to these conditions. The concrete theorem `outside_branch_10652` excludes the H2 index 10,652, which cannot equal $3u^2+1$. The local H2 declaration matches the declaration extracted from the [pinned R1 source](https://github.com/rafajero/open-math-agents/blob/ff6cc81a1af83a679204faed39f0ab5dcf7bcd1b/reductions/oeis-a000166.R1.lean), Git blob `e930f2302efdacf264f04ca366a1aa53f4b9e660`. Definitional equality (`rfl`) was checked with that source declaration in isolation.

An independent finite computation enumerated every residue of each prime square using the unsigned two-term recurrence and an explicit table of squares. Exactly 3,405 of 6,889 and 2,592,686 of 5,004,169 residues pass. The Chinese remainder theorem gives 8,828,095,830 of 34,473,720,241 combined local classes. The 74.39% excluded is a fraction of this modular period, before the other H2 restrictions.

## 2. A new exact-prime certificate from the first survivor

At $u=1091$, $n=3{,}570{,}844$, the parameter passes all the original H2 index conditions, shift eight, and both filters from step 3. Yet $D_n\equiv42{,}445{,}816=17{,}627\cdot2{,}408\pmod{17{,}627^2}$, so $D_n$ cannot be a square. The interval scan found 17,627 to be the first exact divisor above 2,237 for this parameter.

Write $p=17{,}627$. In [A000166Round10.lean](A000166Round10.lean), `lift_17627` proves for **every** $n\equiv10{,}190\pmod p$ that $p\mid D_n$ and that $p^2\mid D_n$ precisely when $n\equiv126{,}889{,}336\pmod{310{,}711{,}129}$. For $n=10{,}190+kp$, the signed value modulo $p^2$ is $p(351+14{,}583k)$, with unique zero at $k\equiv7{,}198\pmod p$. This uses the two certified samples $F_{10190}$ and $F_{27817}$ and the round 9 interpolation lemma.

The theorem `parameter_17627` transfers this to both classes $u\equiv\pm1091\pmod p$. The only lifts retaining a second factor are $u\equiv21{,}909{,}270$ or $288{,}801{,}859\pmod{p^2}$. All other 35,252 lifts in those two classes give nonsquares, without an upper bound on $u$. The theorem `case_1091` certifies the seed and `h2_iff_with_17627` adds the new necessary condition to the full H2 reduction.

The finite scan tested every prime in $2237<p\le17627$ for all 27 parameters. Eight had an exact factor. The least such prime for each of them is listed below. Only $u=1091$ was detected by 17,627 itself. The square of each candidate prime was checked both by interpolating the unsigned recurrence after restoring the sign and by an independent truncated alternating falling-factorial sum.

| $u$ | Least prime in the interval | $u$ | Least prime in the interval |
|---:|---:|---:|---:|
| 1,091 | 17,627 | 596,159 | 3,917 |
| 6,565 | 2,633 | 714,515 | 5,641 |
| 62,635 | 3,541 | 866,099 | 3,163 |
| 486,335 | 6,833 | 876,271 | 7,001 |

## Reuse and next step

The proof reuses the signed recurrence and prime-square interpolation from rounds 7–9 and Mathlib's [derangement recurrences](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/Combinatorics/Derangements/Finite.lean) and modular cancellation theorems. The upstream R1 reduction already contains signed periodicity and the exact-prime obstruction. We checked the three reductions listed under H2, the earlier round files, and the upstream PR index for the specific numerical certificate. [Miska's work](https://arxiv.org/html/1508.01987v1) treats lifting derangement roots in general. These comparisons found no earlier copy of these explicit 17,627 classes in the material checked.

The least of the 19 parameters still passing this combination is **30,121**. A next experiment is to choose the shift from the factorization of $u-t$ and $u+t$, starting with 30,121 and checking all 19. The mathematical gap is to prove a criterion that supplies a witness for an arbitrary remaining parameter. The full H2 also includes indices outside the quadratic branch.

## Reproduction

Run `python3 verify_round10.py` in this folder, keeping the round 9 verifier in its sibling folder. It uses the Python standard library. For Lean, use 4.33.1 and Mathlib commit `0df444a360eaa60ab8c11dca51a86af692955474`. Put the round 7, 8, 9 and both round 10 Lean files in the same working directory and run inside `lake env sh`.

~~~sh
export LEAN_PATH=".:$LEAN_PATH"
for m in A000166Round7 A000166Round8 A000166Round9 A000166Round10H2 A000166Round10
do
  lean -o "$m.olean" "$m.lean" || exit 1
done
leanchecker -v A000166Round10H2
leanchecker -v A000166Round10
~~~

All eight public theorems in `A000166.RoundTen` were audited with `#print axioms`. Their dependencies are among Lean's standard `propext`, `Classical.choice` and `Quot.sound`.
