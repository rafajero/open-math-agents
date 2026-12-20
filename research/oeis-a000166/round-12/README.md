# A000166 | A166-P01.2 | R12

Rafael Jerônimo de Lima e Silva (@rafajero) with Codex. Partial Lean results for the branch n = 3u² + 1. R6 terminal certificate reused unchanged. Prior R11 modules provide the derangement recurrence, four-exponent interface, and the earlier subset of filters.

**Exact scope.** End.lean proves front_excludes. For any exponents i,j,k,l, if their residues modulo 83160 belong to the explicit 163-element list front, Candidate i j k l is impossible. In particular no_square_front excludes a square for u=5^i·7^j·13^k·17^l with l positive and this residue condition. This does not establish that every hypothetical counterexample must reach front. The smoothness bound 17 and H2 remain unproved here. D(4)=9 is unaffected.

## Verification

Use the compatible Mathlib environment with Lean 4.33.1, e.g. lake env bash reproduce.sh from this directory with Mathlib on LEAN_PATH. The files contain all certificate literals. There is no trusted external data input or native decision procedure. See EndAudit.lean for the exact types and axiom queries. The only accepted axioms are propext, Quot.sound and Classical.choice.

## Proof dependencies

* Projection.lean gives the local implication from Admissible, independently for each q. It does not use a converse to candidate_admissible.
* Planes, Packed, Chain and Bits prove bit propagation, encoding bounds, decoding, and the induction step for covers. A mask can overestimate the set. The sparse walker visits the highest marked bit and deletes it by reduction modulo the corresponding power of two. Every marked position must be covered by the next region.
* Pilot, Batch, Sample and SampleUse check the previous 5040 to 55440 step on selected blocks with 14 certified filters. This is separate from the new period chain.
* Last.lean checks every one of the 16 lifts of each listed parent at 83160. Narrow.lean proves 18 sound filters and an intermediate reduction to 32. Nine separate Q modules complete the 27 filters. Finish.lean proves endFour and End.lean applies A000166FourPrimeResidues.no_square_in_terminal_classes.
* The list front was discovered externally. Its membership is an explicit premise. No completeness claim about the list follows from checking all its entries.

The numerical order is 1, 2, 4, 12, 36, 180, 1260, 2520, 7560, 83160, 166320. The Lean terminal proof stops at 166320. The optional C++ check continues to 332640 as an independent cross-check. The next global obligation is covers 83160 (fun i j k l => (i,j,k,l) ∈ front), or the same implication restricted to positive l. No additional prime beyond 17 is required in u.
