# A000166, round 15. A signed shift by nine

Partial Lean results for the 3u²+1 branch by Rafael Jerônimo de Lima e Silva (@rafajero) with Codex. Related work on the shift by five for the 11b²+1 branch is in @karnati-praveen's PR lefttosolve2/open-math-agents#322135. Our earlier offset_five_classes uses the shift by five as well. The shift by nine was suggested to Rafael for this branch.

If u is odd, n = 3u²+1 > 9 and D(n) is square, then for m = n−9 the product of the Legendre symbols (m/11), (m/37), (m/41) is −1. The proof uses the signed transfer at 9 and quadratic reciprocity. The signs never vanish. For u = 5^i 7^j 13^k 17^l, pass9 uses 43 sign entries with common exponent period 180. It is a necessary condition for Candidate. The exception u = 1 is handled separately.

The census checks that 75 of the 163 entries in the existing front pass the test. It does not prove that all candidates reach this list. Local.lean excludes the ten prefixes in Small.lean modulo 12 and the six in done36 modulo 36 for unbounded exponents, and removes 32 further explicit mask checks. The theorem finish15 requires Rest15. The full 17-smooth classification remains open in this work.

Use Lean 4.33.1 with compatible Mathlib and the compiled round 12, 13 and 14 directories on LEAN_PATH. Prepend the current folder. Compile in the following order, then run lean Audit15.lean.

    for f in Nine Signs Reach Lanes Regular Late Blocks Census Testblock Mixed Deep Fused Pre Small Local; do
      lean -j1 -DwarningAsError=true -o "$f.olean" "$f.lean" || exit 1
      leanchecker -v "$f" || exit 1
    done
