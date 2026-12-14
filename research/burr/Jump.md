# Burr L13-M · freeing predecessors by skipping path vertices

Partial progress on [R1.H2](https://lefttosolve.com/p/opg-oriented-trees-in-n-chromatic-digraphs.R1.H2). Start with the path x_(c−1) → … → x₀ and the arc xᵣ → w, 2 ≤ r < c. Add d leaves, each pointing to a base vertex. Put k=c+1+d. All results below use the exact underlying chromatic threshold 2k−2 on an arbitrary finite host. They also hold after reversing every arc. The cases with r ≤ 1 were handled earlier.

## Two consequences

* All d leaves may point to a single xᵢ with i ≥ r. Write a=c−1−i and let D be floor(r/2) if i>r and floor(r/2)−1 if i=r. It suffices that D=0, or that a≥2 and 2D≤a+1, or that d+D≤a. In particular there is no limit on d at x₃ when r=3, for any c≥4. For i>r, a≥r suffices for every r and every d.
* At r=3 let i be the largest occupied index. Suppose i≥3 and either i=3 or a≥2. The d leaves can be distributed arbitrarily among x₂,…,xᵢ with at least one at xᵢ. This includes the formerly obstructed c=7, i=4 example for every d>0.

These are Jump.concentrated and Jump.three followed by Jump.embed or Jump.embedDual. The first consequence allows one occupied vertex at unbounded fork distance. The earlier Wide theorem required at least 2r+4 for d>0 at this threshold.

## Full sufficient test

Choose i≥r with no path requests above i and apply the same condition on a,D,d as above. Label the possible targets as follows.

| Target | Penalty |
|---|---:|
| xᵢ | 0 |
| xᵣ when r<i | r−2 |
| Other xⱼ with 2≤j<i | r |
| x₀, x₁, w | r+2 |

For each occurring penalty h require that at most d−floor(h/2) leaves have penalty at least h. This is Jump.Profile, written with doubled inequalities to avoid truncated subtraction. It allows some additional profiles involving w and the bottom two positions. This test and [Wide](Wide.md) are alternative sufficient conditions.

## Proof

Use [Wide.longFork](WidePaint.lean) with m=c+d−2 and trace a path on c+a+2d vertices with a fork at rank 2r. The top required rank is c+a+2d+r−1 ≤ 2m+2 since i≥r. Keep the bottom l=i+1 vertices P and the extra tip w. The path ranks are strictly increasing with index and lie in [1,l+r−1] on P. Set B=P∪{w}.

For a vertex x of B take its rank certificate t and put I=N⁻(x)∩pool(t), with 2|I|+t≥2m+1. The pool consists of unmarked vertices and ranks above t. Counting |I∩B| once by size and once by rank, excluding x both times, gives 2|N⁻(x) outside B|+r+2≥2(a+d).

For x=xⱼ, j≥2, count P alone. Its immediate successor y cannot point back. If y is above t then |I∩P|≤l−2 and |I∩P|+t≤l+r−3 by excluding x and y. Otherwise two lower vertices lie outside the pool, so |I∩P|≤l−3 and |I∩P|+t≤l+r−2. Thus 2|I∩P|+t≤2l+r−5. Charging w costs at most one predecessor, and costs none at the branch. This proves the last three penalties before the upper path is chosen. Reserving any a more vertices loses at most a places. See JumpSlots.

At xᵢ there are at least a+d−D predecessors outside B. Index the remaining path Q from 0 through 2a+2d−1, starting just above xᵢ. Call j good when Qⱼ points to xᵢ. Index 0 is good when a>0. Use an interval [b,b+a) starting at a good index. It suffices to leave d good indices before b, or to use at most a−D good indices inside the interval.

If D=0 take b=0. When d+D≤a, the first interval works or it contains more than d good indices, in which case take its last good index as b. Otherwise a≥2 and 2D≤a+1. Maximize a good b≤a+2d satisfying b≤2 times the number of good indices before b. If fewer than d precede b then b<2d. If more than half the interval is good, its last good index j is larger than b and at most b+a−1. There are at least (j−b)/2 additional good indices before j, contradicting maximality. Thus at most floor(a/2)≤a−D places are lost. The empty upper path needs no link. See JumpWindow, JumpChoose and JumpBase.

In any nonempty set of requests choose one with smallest penalty h. Its list of available predecessors has size at least d−floor(h/2), which covers the entire set by the test. Finite Hall gives the injection. Jump.reduceJump retains the exact Burr statement under a residual hypothesis. That hypothesis is open.

## Checks and boundary

Compile JumpWindow, JumpTrace, JumpSlots, JumpChoose, JumpBase, JumpBound in order after WideFinal. Lean 4.33.1 with reduced local statement imports. All 13 printed axiom lists contain only propext, Classical.choice and Quot.sound. Reused the existing rank construction, Density.pruneHost and Mathlib's finite Hall theorem. Checked the public Burr boards and related results in arXiv 2402.19351 and 2609.18175. No priority claim.

Run python check_jump.py beside check_wide.py. This checks 13,600 windows, 6,558 profiles for r=3, the T16 repair and a limit of the interval argument. In T16 the path 10,9,7,6,5,4,3 with w=2 leaves 8 free to point into 7. The repair uses a vertex of rank zero and directly checks the arcs.

For r=6, i=7, a=4, d=6 consider 21 upper vertices with exactly positions 0,3,6,9,12,15,18 pointing to the pivot and no other free predecessors. This meets the numerical supply bound of seven. Every admissible length-four interval consumes two of them, leaving five. This is an abstract obstruction to relying on this bound and one interval. It makes no assertion that a ranked host forces this pattern. A next direction is to use the second lower successor inside the upper path to bypass an additional occupied vertex, or change the traced suffix.
