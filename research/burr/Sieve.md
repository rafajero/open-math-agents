# Burr L13-S · Hall obstructions outside a low prefix

Partial result for [R1.H2](https://lefttosolve.com/p/opg-oriented-trees-in-n-chromatic-digraphs.R1.H2). Use the directed path x(c−1) → … → x(0) and x(r) → w with 1 ≤ r < c. Attach d leaves each sending one arc to any base vertex, and put k=c+1+d. Multiple leaves may use the same destination. All embeddings allow extra arcs.

## Result

Let q(b) count the **distinct** destinations in {x(b),…,x(c−1),w}. In a finite digraph with underlying chromatic number at least 2k−2+2h, h ≥ 0 integral, it suffices that for some 0 ≤ b ≤ c

    q(b) + 2h ≥ max(r+b+((r+b) mod 2), 2r−2b).

This works for the global reversal too. See Sieve.Spread, Sieve.embed and Sieve.embedDual in [Sieve.lean](Sieve.lean). At h=0 a sufficient condition independent of locations is q(0) ≥ 2r−⌊r/3⌋, by taking b=⌊r/3⌋ and losing at most b destinations (Sieve.simple). The corresponding [Wide](Wide.md) bound was 2r+4. Keep Wide as an alternative for positive h because it counts 4h. At r=3 taking b=1 requires four destinations other than x(0), which itself may receive arbitrarily many leaves. At r=14 the location-independent requirement drops from 32 to 24. The count does not bound the multiplicity at any destination.

## Proof

Use the orientation, Wide.longFork and Jump.forkTrace with m=c+d+h−2. For base image B the path ranks are distinct and at position i they are positive and at most r+i. The tip rank is positive and below 2r. Let P be the b images of the first b positions, counting from x(0).

Suppose a set J of requests violates Hall. Let S be their base targets and U their available predecessors outside B. Put e=d+h−1−|U| ≥ d+h−|J|. At a target x the rank certificate gives a cutoff t below its rank. Write I for the predecessors of x with rank zero or greater than t. Then

    2c−1+2e ≤ 2|I ∩ B| + t.

If t ≥ 2r−1 the tip is excluded, and so is x by orientation. At most c+r−2−t path vertices can contribute, a contradiction. Hence t ≤ 2r−2 (Sieve.cutoff).

Put T=S ∖ P. For nonempty T choose x in T with at most (|T|−1)/2 predecessors in T by orientation. If t+1 < r+b, charging B ∖ T and these internal predecessors gives |T|+2e ≤ t+2 ≤ r+b. Otherwise the b vertices in P have ranks at most t and cannot contribute. This improves the same bound to |T|+2e ≤ t+2−2b ≤ 2r−2b. Both upper bounds on |T|+2e can be rounded down to the nearest odd integer. Indeed 2 times the internal indegree is at most |T|−2 when |T| is even, saving one in each calculation. If T is empty, Jump.reserve at any target gives 2e ≤ r, which suffices for r ≥ 1. This proves Sieve.count.

Now q(b) ≤ |T|+d−|J|, which implies q(b)+2h ≤ |T|+2e, contrary to the hypothesis. Sieve.fill applies Mathlib's finite Hall theorem. Sieve.reduce extends Bridge.reduce under a remaining open hypothesis. The general fork problem and Burr remain open in this work.

## Scope and reproducibility

At r=3, b=1 the scalar bounds allow t=2, |T|=3, e=0. This is only equality in the relaxed count. It gives no counterexample to the embedding. A next step is to use the obligatory path arcs to rule out an internally regular triple or to change the base.

Compile Sieve after BridgeReduction with Lean 4.33.1 and project Mathlib. All seven axiom reports contain only propext, Classical.choice and Quot.sound. The local statements use reduced imports and have two placeholders outside these dependencies. Run python3 check_sieve.py without optimization. Its 44,943 diagnostics include all 24,608 support masks with 4 ≤ c ≤ 10 and 3 ≤ r < c. Of those masks, 13 meet the old Wide spread inequality, 3,396 meet the new simple inequality and 4,274 meet the prefix test. These compare the three inequalities alone. Other methods cover additional cases.

Compared with the main and subsidiary project boards, WideHall, JumpSlots, JumpTrace, Arm, Lower, Bridge, and Mathlib Combinatorics.Hall.Finite. No priority claim.
