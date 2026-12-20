# A000166 · A restriction on the four exponents in the square branch

Rafael Jerônimo de Lima e Silva (@rafajero) with Codex. This is a partial theorem in the branch n = 3u²+1, continuing round 15.

Let u be positive and have no prime factor greater than 17. Consider the four multiplicities of 5, 7, 13 and 17 in u. If at most one of these is nonzero modulo 36, D(3u²+1) is a square exactly when u = 1. The multiplicities are unbounded. See A000166.Quad.R16.square_iff_axis in Result16.lean. The result allows the other primes 2, 3 and 11 in the input by using factor17 on a putative nontrivial solution. The two full statements with no multiplicity restriction do not follow without a further coverage proof.

The four axes modulo 36 have 141 distinct points. The early tests and gate_ok reduce the checks to the certified lists, including two points already handled in round 15. The six Axis modules and the previous proofs exclude all of them. A second certificate (Boxes, Grid0 through Grid4 and Exclusion) excludes 955 patterns of linear congruences. For d dividing 180 the formula 145x + 36y reconstructs the residue modulo d from x modulo 36 and y modulo 5. This allows several prefixes to use a common mask. The signs use the round 15 shift by nine.

Words through Tables16 verify all 30 rules in the lift from 180 to 1260. A seven-bit selector is split into three and four bits. The two packed tables store 8 and 16 unions of planes. The identity allRowsEq proves equality with the prior checker for every input. The two Cache modules give additional verified prefixes. The implication finish16 still assumes Rest16.

Use Lean 4.33.1 and compatible Mathlib with compiled modules from rounds 12–15 on LEAN_PATH. In this directory, run

    export LEAN_PATH="$PWD:$LEAN_PATH"
    for m in Words Lookup Fast Prepared Part0 Part1 Part2 Part3 Part4 Tables16 Boxes Grid0 Grid1 Grid2 Grid3 Grid4 CacheLive CacheDense Exclusion Axis0 Axis1 Axis2 Axis3 Axis4 Axis5 Result16
    do
      lean -j1 -DwarningAsError=true -o "$m.olean" "$m.lean" || exit 1
      leanchecker -v "$m" || exit 1
    done
    lean -DwarningAsError=true Audit16.lean

All numeric certificate data are checked in Lean. No external enumeration is required.
