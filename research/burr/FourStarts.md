# Burr L13.4 BB · a fourth disjoint continuation

Rafael Jerônimo de Lima e Silva (@rafajero) with Codex, 15 December 2026. Partial progress on [R1.H2](https://lefttosolve.com/p/opg-oriented-trees-in-n-chromatic-digraphs.R1.H2). Extends [BA](Tails.md) with the same OMA formulation, reduction and credits.

Take x(c−1) → … → x(0) with x(r) → w, 3 ≤ r < c. Add p leaves pointing to path vertices and t leaves pointing to w. Write d=p+t, k=c+1+d and h=max(0,⌊(r−1)/2⌋−p). The threshold is χ ≥ 2k−2 on the underlying simple graph. Both the tree and its global reversal embed, with extra host edges allowed, under the following sufficient condition.

Suppose all path requests besides the source are at i, with any multiplicity. Put D=c−1−i and ε=0 if the source receives a leaf, 7 otherwise. The new case is

    4(i+h+1)+5t ≤ 4c,      D+8p+ε ≤ 8t+24.

In particular, the width condition suffices for t≤4p+12. All prior alternatives are retained. See [One and bounded](BB/BBSingle.lean) and [contain and containDual](BB/BBGroup.lean).

## Count

Use the shifted path and cut argument in [BA](Tails.md) in the residual case, first assuming a source leaf. With X=i+s, N=c−1−X and Y the starts strictly between c and c+s, the successor and the last permissible start at most c give

    N+R+⌊s/2⌋ ≤ |Y| ≤ s−1,      R=t−p+3.

Here p≤t+2 in the hard case. The old cut charges at most p−2 exceptions per test plus the last start. If |Y|≤3N then N≥2R and N+s≥8R+1. This contradicts the width bound. Removing the length-N intervals at the two extremes leaves more than N choices, whose extremes give two more starts. See [fourGaps](BB/BBWidth.lean).

Restore the prefix for each start. With B old senders after X and e external senders, the four failures would give 4B+3e≤4(t−1). But B+e≥c−i−h−2 and e≤t−1. The first displayed bound excludes this. See [quadruple](BB/BBFour.lean). Cropping an empty source into a new leaf decreases D by one at an internal site and increases p by one, giving the seven-unit adjustment.

## Limit and checks

For r=2b+1, a=c−1−r=b+19, one leaf each at the source and pivot, t=16, the new case covers 23≤b≤117. For b≥118, [beyond](BB/BBLimit.lean) excludes the combined criterion on this presentation. It says nothing against the existence of the embedding. At N=2R and s=6R+1 the two numerical estimates alone allow exactly 3N starts.

Lean 4.33.1 with Mathlib v4.33.1 and selective OMA imports. [Five modules](BB/new_BB.txt), [kernel replay](BB/kernel_BB.txt), [12 axiom checks](BB/axiomas_BB.csv) and [audited signatures](BB/audit_BB.txt). Standard axioms only. [The arithmetic test](BB/check_BB.py) reads sample_BA.csv from the archived BA package, or its regeneration by check_BA.py. Among the 17,033 BA profiles the 64 missing single-site cases enter, leaving 386 with multiple sites. Among 122 further distinct boundary tests 79 enter, leaving 43. No hosts were sampled. F4 and R1.H2 remain open here.
