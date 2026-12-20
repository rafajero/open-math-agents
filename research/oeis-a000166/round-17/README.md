# A000166 · A lifting condition modulo 121 for square derangement numbers

Rafael Jerônimo de Lima e Silva (@rafajero) with Codex. Partial result in the branch n = 3u² + 1. The general case for prime divisors at most 17 remains open.

For any even n such that D(n) is a square, n ≡ 5 (mod 11) forces n ≡ 38 (mod 121). The proof checks the complete signed recurrence modulo 121. In the four-exponent reduction of rounds 12–16, let i,j,k,l denote the multiplicities of 5,7,13,17 and E = 19i + 7j + 46k + 49l. For a nontrivial candidate with E ≡ 2 (mod 5), E ≡ 32 (mod 55). Hence l ≡ 2 + 5i + 3j + 4k (mod 11). This reduces the corresponding lift to 11³ positions. The filter cuts the previously narrowed terminal list from 75 to 53 entries. Reaching the list for every candidate remains to be proved.

Theorem A000166.Quad.R17.square_iff_family in Strata17.lean assumes u > 0, all prime factors of u at most 17, and any one of these four conditions on the multiplicities.

- At least three are multiples of 36, as in round 16.
- All four are congruent modulo 36.
- All four are divisible by 18.
- All four are congruent modulo 11 and E ≡ 2 (mod 5).

Under these hypotheses D(3u² + 1) is square if and only if u = 1. Zero multiplicities are allowed. The first three cases use the previous factorization and terminal exclusion, the shift by nine and verified blocks. In the last case the affine relation would give 0 ≡ 2 modulo 11.

Crt17 and Shared separate each linear form into the parent contribution times 52921 and the new residues modulo 11 times 30240. Bundle17 certifies 320 exclusions grouped by their common first rule. Sub17 allows inclusion of the selected masks. Census17 verifies 3194 distinct parent codes and proves their exclusion from all genuine candidates. These are sufficient exclusions. No external enumeration is needed to check them. Compact17 through Join17 certify the two intermediate lifts using 54 tables. Six17 gives an alternative joint lift. Result17 proves the two implications conditional on Rest17.

Use Lean 4.33.1 and compatible Mathlib with the modules of rounds 12 through 16, including Census, on LEAN_PATH. From this directory run

    export LEAN_PATH="$PWD:$LEAN_PATH"
    for m in Lift121 Crt17 Shared Sparse17 Bundle17 Stamp Sub17 Set17x0 Set17x1 Set17x2 Set17x3 Census17 Compact17 Piece0 Piece1 Piece2 Piece3 Piece4 Piece5 Both Join17 Six17 Family0 Family1 Family2 Family3 Family4 Strata17 Result17
    do
      lean -j1 -DwarningAsError=true -o "$m.olean" "$m.lean" || exit 1
      leanchecker -v "$m" || exit 1
    done
    lean -DwarningAsError=true Audit17.lean

This continues the prior rounds and their credits. The earlier shift by five in the 11b²+1 branch by @karnati-praveen motivated the shift by nine used in round 15. The present modulus 121 argument uses the derangement recurrence directly.
