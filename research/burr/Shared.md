# Burr L13 · a joint count for leaf requests on a directed path

Partial result for [R1.H2](https://lefttosolve.com/p/opg-oriented-trees-in-n-chromatic-digraphs.R1.H2). Let k=c+d≥2. Use a path of c≥1 vertices indexed from the sink, with arcs x_(i+1) → x_i, and d more leaves pointing to positions u(z). Occupancy counts **distinct** positions receiving at least one of those extra leaves.

[occupiedBound](JointComb.lean) proves that if at least two thirds of the positions are occupied, every finite digraph of underlying chromatic number at least 2k−2 contains this tree. The spine length and the individual positive loads are unrestricted. The host may have arbitrary short cycles. The result also holds after global reversal. A bijection taking target arcs to these prescribed arcs is the formal shape assumption. No induced copy is required.

## General test

The following target-only test works even below two thirds. For each occupied i, let e be the number of leaves strictly closer to the sink. Keep the positions at indices ≥i that carry extra leaves. Accept i if either

* i ≤ 2e+2, or
* for some t≥1 the sum of the t smallest retained indices is strictly less than t²+2te.

All occupied indices must pass. For example positions 3,4,5,6,8,9 on a ten-vertex spine, with one leaf each, pass. Their sum is 35<36, while the earlier spacing test already fails at 3. [subsumes](JointComb.lean) proves the inclusion of the earlier spacing case.

### Why only tails must be checked

[JointTest](SharedHall.lean) tests every nonempty subset J of the d requests with e=d−|J|, using any subset of the requested positions in the second inequality. [tails](TailTest.lean) proves equivalence to testing the entire tail starting at each occupied index. For fixed size the smallest indices minimize the sum.

Indeed take i least in J. Write E for the number of leaves strictly before i. If i>2e+2, then i>2E+2 and the full tail uses the sum test. Suppose its witness has b+r indices and r of them are absent from J. Then E+r≤e and the missing indices cost at least ri. Since i>2E+2r, the b remaining indices have sum strictly below b²+2be. This also forces b>0. The converse takes J equal to the entire tail.

### Joint Hall bound

As in [SpineIn](SpineIn.lean), prune loops, keep one direction per adjacent pair and take an injective path with 2 indeg(x_i)+i ≥ 2k−3. For a request set J let U be the union of its available predecessors outside the path. If |U|<|J|, the single-position argument in [SpineComb](SpineComb.lean) excludes the first inequality. For the second, choose t witness positions S. Each has at most c−t potential predecessors on the path outside S. Inside S the total number of arcs is at most t(t−1)/2 by orientation. Summing the degree bounds gives

    t(2k−3) ≤ 2t(|J|−1+c−t) + t(t−1) + sum(S).

Consequently sum(S) ≥ t²+2t(d−|J|), contradicting the witness. Hall now assigns all leaves injectively. See [internalBudget](SharedCount.lean) and [jointly](SharedHall.lean).

For the two-thirds corollary let t count all positions in J. The full support has at most t+e elements. Thus 2c≤3t+3e. The sum of t distinct indices below c is at most t(2c−t−1)/2, strictly below t²+2te. This proof uses no restrictions on the host beyond the chromatic threshold.

## Why improving a fixed path alone has a limit

[SharedLimit](SharedLimit.lean) checks a tournament on 24 vertices, c=9 and d=4. The path 8→…→0 meets the degree requirements. At positions 5,6,7,8 the free predecessor set is always {9,10,11}. No injection exists there. The path 17→…→9 works with leaves 18 through 21.

The following written construction gives examples approaching occupancy 2/3 from below. Let a≥2 be even, g=a+3, c=g+2a, d=2a. In a tournament on 2k−2 vertices label the spine 0 through c−1 and occupy its last 2a positions, one leaf each. Orient the first g positions from higher to lower, and from this first group into the occupied group except for g→g−1. Write the occupied positions as E_j=g+2j and O_j=g+2j+1. Within each parity orient from higher to lower. Let O_j→E_l exactly when (j−l) mod a < a/2. This preserves the path.

Order the external vertices transitively from higher to lower, all pointing to the first group. Exactly the first d−1 external vertices point to every occupied vertex. The remaining arcs go the other way. For an occupied position g+2j or g+2j+1 the internal indegree within the occupied group is a−1−j+a/2. The first group adds g except at E₀ where it adds g−1. Including the d−1 common external predecessors gives 2 indeg(x_i)+i ≥ 2k−3 throughout. The first group alone has enough external predecessors for its degree inequalities. The fixed path fails Hall by one. A disjoint copy exists in the external transitive tournament since it has at least k vertices. This limits the guarantee for an arbitrary path satisfying those degree inequalities. It does not limit Burr's conjecture.

## Verification and boundary

Lean 4.33.1 with reduced imports. After [Pairs](Five.md), compile SharedCount, SharedHall, TailTest, JointComb and SharedLimit in order. The 15 audited declarations use only propext, Classical.choice and Quot.sound or a subset. [reduceJoint](JointComb.lean) replaces Comb and its reversal in the earlier residual by JointComb and its reversal. The residual remains an open premise.

Run [verify_joint.py](verify_joint.py) with Python 3. It compares the support-subset test to the tail test on 11,201 nonempty profiles with 2–7 positions and loads 0–2 or 8–12 positions and loads 0–1. The new test accepts 8,490 including 62 beyond spacing. These are profile counts, not counts of nonisomorphic trees. The script also checks the construction for 50 even a from 2 through 100. The parametric construction above is informal. The single 24-vertex obstruction and the universal embedding results are checked in Lean.

The next target is to reselect a path at a deficient set with common predecessors, starting with a deficit of one. Concentrated leaves and general changes of direction or branching among mixed vertices remain outside the uniform result.
