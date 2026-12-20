# A000166 · Twelfth powers and two lifts of the derangement index

Rafael Jerônimo de Lima e Silva (@rafajero) with Codex. This continues the four-exponent reduction of rounds 12–17, including the shift by nine motivated by @karnati-praveen's shift by five in the other branch. All statements below concern partial progress. The unrestricted bound 17 and the full square branch remain open.

If x is positive and every prime factor of x is at most 17, then D(3x²⁴+1) is a square if and only if x=1. See A000166.Quad.R18.twelfth_power. More generally, for positive u with the same prime bound, the criterion D(3u²+1) square iff u=1 holds when all four multiplicities of 5,7,13,17 are multiples of 12. It follows from factor17 for a putative nontrivial solution, the previous exclusions and a finite check of all 3⁴ residues of these multiplicities modulo 36. The proof requires no size bound. See gate12_ok, not12 and square_iff_family18.

Two arithmetic conditions hold for any even n with D(n) a square. If n ≡ 28 mod 31, then n ≡ 369 mod 961. If n ≡ 26 mod 37, then n ≡ 433 mod 1369. The proofs check the signed recurrence modulo each prime square. The following additional exclusions are incorporated into square_iff_family18. For a nontrivial four-exponent candidate with multiplicities i,j,k,l in the order above, put A = 440i+193j+401k+262l and B = 545i+104j+371k+79l.

- A ≡ 1 mod 15 forces A ≡ 361 mod 465.
- B ≡ 10 mod 18 forces B ≡ 316 mod 666.
- Under both premises, l ≡ 152+779i+697j+133k mod 1147.

These give conditional restrictions on the exponents beyond the previous period. A residue modulo 7560 alone does not specify the two extra coordinates modulo 31 and 37.

The verifier in Support18 allows an actual mask V to differ from the reference mask T outside the current support S. It suffices that S ∩ V ⊆ T. It then replaces S by S ∩ T. Plane18 supplies a sufficient test on the active planes. Full18 uses four CRT coordinates without the special hypothesis of round 17. Gains18 and Other18 verify concrete exclusions. Batch18, Pilot and Families18 cover an entire additional prefix (14,9,17,31) modulo 36, including its nonempty continuation. The global implication in Result18 still requires Rest18.

Use Lean 4.33.1 with compatible Mathlib and compiled dependencies from rounds 12–17 on LEAN_PATH. From this directory run

    export LEAN_PATH="$PWD:$LEAN_PATH"
    for m in Power31 Power37 Arithmetic18 Support18 Full18 Plane18 Gains18 Other18 Batch18 Pilot LiftBlock0 LiftBlock1 LiftBlock2 LiftBlock3 LiftBlock4 LiftBlock5 Families18 Result18
    do
      lean -j1 -DwarningAsError=true -o "$m.olean" "$m.lean" || exit 1
      leanchecker -v "$m" || exit 1
    done
    lean -DwarningAsError=true Audit18.lean
