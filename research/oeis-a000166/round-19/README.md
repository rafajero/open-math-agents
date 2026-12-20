# A000166 · Ninth powers and shared prefixes

Rafael Jerônimo de Lima e Silva (@rafajero) with Codex. Partial results for the square case, continuing rounds 12–18. The shift by nine in the dependencies was motivated by @karnati-praveen's shift by five for a different branch.

For every positive x with all prime factors at most 17, D(3x¹⁸+1) is a square if and only if x=1. See A000166.Quad.R19.ninth_power. In fact it suffices that the four multiplicities of 5, 7, 13 and 17 in the parameter u are all multiples of nine. The reduction factor17 restricts any hypothetical nontrivial solution to these four primes. The proof in Ninth uses 256 residue combinations modulo 36, previously checked exclusions and 100 new certified blocks. There is no size bound.

Prefix19 proves that a surviving bit must pass through the common prefix and each private suffix. Each transition uses either an exact residue label or an arbitrary union of planes checked against the current support by selector_sound. No condition modulo 121 is needed for this four-coordinate construction. Reach19 shows that the entire residue class (16,32,28,4) modulo 36 is covered using levels and the verified destinations of NewRoot. Exact and Merge provide further finite exclusions. Result19 gives an enlarged partial classification and a conditional reduction. Rest19 is still required for the two unrestricted statements. Neither the general bound 17 nor the entire official H2 is claimed.

With Lean 4.33.1 and compatible Mathlib, place the compiled dependencies from previous rounds on LEAN_PATH. Run from this folder

    export LEAN_PATH="$PWD:$LEAN_PATH"
    for m in Prefix19 Nine0 Nine1 Nine2 Nine3 Nine4 Nine5 Nine6 Nine7 Ninth NewRoot Reach19 Exact Merge Result19
    do
      lean -j1 -DwarningAsError=true -o "$m.olean" "$m.lean" || exit 1
      leanchecker -v "$m" || exit 1
    done
    lean -DwarningAsError=true Audit19.lean
