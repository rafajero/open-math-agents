# Burr L13-P · Moving the fork and reserving incoming leaves

This is a partial result for [Burr's conjecture](https://lefttosolve.com/p/opg-oriented-trees-in-n-chromatic-digraphs). The host is a finite digraph whose underlying simple graph has chromatic number at least 2k−2. Embeddings preserve arcs and need not reflect non-arcs.

Start with the path x_(c−1) → … → x_0 and the extra edge x_r → w, where 1 ≤ r < c. Put a = c−1−r. Add d distinct new leaves, each sending one arc to a prescribed vertex of this base. Thus k = c+1+d. The results below also hold after reversing every arc. All subtractions in the Lean predicates are natural-number subtractions.

## Two destinations

**Drift.unrestricted** in [DriftBound.lean](DriftBound.lean). If a ≥ 3r−3, there is a copy for every number l of leaves at x_r and t at w, with d=l+t. Both loads can be arbitrarily large, independently. No common-successor hypothesis from [Relay](Relay.md) is required. The theorem uses Relay.target as its exact tree. Drift.embedPair handles a relabelled Fin k target, allowing deletion of arcs. The earlier Fork theorem handles r=1.

**Drift.pair** also applies for r≥2 when any one of the following holds. Write p=⌊(r−2)/2⌋.

1. 2l≥r+1 and Jump.Room (r−2) a d. Here Room(h,A,d) means h≤1, or A≥2 and 2⌊h/2⌋≤A+1, or d+⌊h/2⌋≤A.
2. The predicate [Enough](DriftPair.lean) with a>0. Put L=t+r−(l+1), J=(d+p−1)+L and F=p+J−t. Require d+p≤a, L≤a, l+F≤a and J+(l+F−1)≤a+2d.
3. The predicate [Few](DriftFew.lean) with a>0. Put S=p−t, L=t+r−1, J=(l+S−1)+L and F=⌊(r+J−2)/2⌋. Require l+S≤a, L≤a, l+F≤a and J+(l+F−1)≤a+2d.
4. The [iterated move](DriftMany.lean) for t≥r, a≥3r−3 and l+2r−2≤a.

To get the uniform threshold, use route 1 if 2l≥r+1. Otherwise use 3 for t<r and 4 for t≥r. The arithmetic is proved in [DriftRange.lean](DriftRange.lean). There is no restriction on t relative to c in the uniform result. The previous Relay.embedPoint still covers t=0 at any arm length.

### Proof of the movement estimate

Pass to an oriented spanning subdigraph preserving the underlying graph. Put m=c+d−2 and n=r+1+2a+2d. Wide.longFork and Jump.forkTrace give an increasing-rank trace g_0,…,g_(n−1), with arcs g_(i+1) → g_i, and a vertex w outside it with g_r → w. The positive ranks satisfy f(g_i)≤i+r, f(w)<2r. The reserve inequality says that at every positive-rank x there is a cutoff q<f(x) with 2m+1≤2|N⁻(x)∩pool(q)|+q, where the pool comprises vertices of rank zero or rank above q. In particular |N⁻(w)|≥c+d−r.

In a section P of length c with P_r → w, take the last i in [r,r+L] pointing to w. Among the first i−r vertices of P, at least

    |N⁻(w)| + L − c − |N⁻(w) outside P|

point to w. Indeed the r+1 middle positions and the c−r−L−1 positions above the search interval are the only other possible hits. This is [Drift.lastHit](DriftTip.lean). If fewer than d predecessors of w are free, the lower bound is L+1−r. When the fork already has d free positions and fewer than t are free at w, it improves to L+1+l−r. The two disjoint assignments are proved in [DriftJoin](DriftJoin.lean) and [DriftFront](DriftFront.lean).

For the single-move arguments, [Drift.short](DriftShort.lean) chooses a jump of at most D+s−1 above a fixed fork if D+s≤a and the available supply before selecting the upper arm is at least a+D−s. A sparse initial window works immediately. Otherwise take the last hit among the first D+s positions. At least D earlier hits remain free. Routes 2 and 3 apply this first for D=d or D=l, respectively, then use lastHit. In route 3 the second count discards the old prefix and charges only the t reserved vertices. This gives the new fee ⌊(r+j−2)/2⌋ at shift j, as proved in [DriftReuse](DriftReuse.lean).

For route 4 let H(j) count the predecessors of w strictly before g_j. Assume no copy. Maximize j with g_(r+j) → w, j≤2t+r−2, either j=0 or r+j≤2H(j)+2, and v≤2H(v)+3r−3 for every v≤j. If H(j)<t, then r+j≤2t+2. Jump.inside gives l free positions at the current fork on the contiguous section starting at j. Thus fewer than d are free at w. Apply lastHit with L=3r−3 at zero and L=2r−2 subsequently. The move e=i−r is positive and gains at least L+1−r hits, preserving the inequalities. This contradicts maximality. See [DriftSlide](DriftSlide.lean) and [DriftMax](DriftMax.lean).

For the final fork choose its reserve cutoff q first. Among the H(j) earlier hits take t vertices U, giving priority to hits before min(j,q−r). Those early hits have positive rank at most q. The prefix inequality gives 2|U∩pool(q)|+q≤2t+4r−3. At most r−1 vertices of the shifted prefix up to the fork can be predecessors, since the fork and its next vertex down the path are excluded. Deleting U as tails leaves a+l−(2r−2) available. The short jump now supplies l positions disjoint from U and the new path. See [DriftCut](DriftCut.lean) and [DriftReserve](DriftReserve.lean).

## Arbitrary additional destinations

**Drift.embedMixed** in [DriftHall.lean](DriftHall.lean). Choose i≥r≥2 on the path. Put A=c−1−i, l equal to the number of incoming leaves at x_i, h=r−2 if i=r and h=r otherwise. Require 2l≥r+1 and one of the following [Span](DriftAnchor.lean) conditions.

- h≤1.
- A>0, d+⌊h/2⌋≤A and r+(d+⌊h/2⌋−1)≤i+2l+2.
- Room(h,A,d) and r+A+2d≤i+2l+2.

All d−l remaining leaves may be placed anywhere on the base, including w and vertices above i. For example r=3, i=3 and l≥2 work for every A and d≥l. For large r a simple sufficient choice is i≥r+d+⌊r/2⌋ and A≥d+⌊r/2⌋, with 2l≥r+1. The earlier Jump.Profile required all occupied path indices to be ≤i.

The jump at x_i gives a list of size at least d there. If its length is b, then r+b≤i+2l+2. For a low cutoff q<i+1+r use the old prefix estimate and charge the A upper positions. At a higher cutoff the entire prefix and w have disappeared from the pool. The upper segment has A distinct ranks below c+r+b, hence at most min(A,c+r+b−q−1) vertices remain in the pool. In both cases, writing C for all base vertices in the pool, 2|C|+q≤2c+2l. The target vertex itself is in C and is not a predecessor. Integrality yields at least d−l free positions at every target. This is [Drift.gap](DriftGap.lean). A Hall subset meeting the l designated leaves sees at least d candidates. A subset avoiding them has size at most d−l.

**Drift.reduce** extends Relay.reduceMixed. Its premise still requires the full residual case. It is a conditional reduction with the original Burr type as conclusion. The full conjecture and general L13.4 remain unsettled by this work.

## Diagnostics and reproduction

The earlier r=14, a=10, l=t=1 profile is outside all four pair tests. The first a accepted by those tests at these loads is 30. A local obstruction to shortening the first search to 2r−2 occurs when exactly the first r−1 positions miss w. Then H(e)=max(0,e−r+1), so r+e≤2H(e)+2 first holds at positive e=3r−4 for r≥3. This refutes the proposed invariant with a shorter first search under the count alone. It makes no assertion that the profile is forced by a host. The graph in Relay.md has a copy. A possible next step is to exploit the rank cutoff of w together with the path edges to control where the misses occur.

Run `python check_drift.py` for 184,469 checks of counts, masks and profiles. The 62,400 two-load parameter tuples include 27,356 accepted by Range, of which 17,924 miss route 1. Among 79,127 small multisets, 3,884 pass Mixed. For the first valid i, 1,185 have occupied path indices strictly on both sides of i and 137 of these also use w. These are arithmetic diagnostics. They do not count graphs, establish novelty, or measure progress towards all trees.

Lean 4.33.1 with the project Mathlib. Compile after RelayBlock in this order.

DriftShort DriftTip DriftStock DriftSection DriftJoin DriftPair DriftFront DriftSlide DriftMax DriftCut DriftReserve DriftMany DriftReuse DriftFew DriftRange DriftBound DriftGap DriftAnchor DriftHall

All 35 new declarations have explicit axiom checks. Only propext, Classical.choice and Quot.sound occur. The local statement modules use focused imports and retain two reference placeholders outside the proof dependencies. Consulted the project boards, the local Wide, Jump, Arm and Relay files, Mathlib Digraph and the finite Hall theorem, and the [general bound of Bessy, Gonçalves and Reinald](https://arxiv.org/abs/2402.19351). No claim of priority.
