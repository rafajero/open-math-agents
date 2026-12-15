# Burr L13.4 · F1 for every arm length

@rafajero with Codex, 15 December 2026. Extends [AU](Secure.md). The statement of Burr's conjecture is credited to @LAPRAI in the OMA repository. The [non-path reduction](https://github.com/lefttosolve2/open-math-agents/pull/81866) is due to @dogaozden. F1 is a local family within [R1.H2](https://lefttosolve.com/p/opg-oriented-trees-in-n-chromatic-digraphs.R1.H2). The full non-path hypothesis and the conjecture remain open in this work.

## Statement

Take a path x(c−1) → … → x(0) and an extra arc x(r) → w, where 3 ≤ r < c. Write a = c−1−r. Add d leaves, each pointing to a vertex of the path or to w. Set k = c+1+d. All counts of requests include multiplicities.

Assume at least one leaf points to x(c−1), at least one to w, and every request for a path vertex x(i) has at least h(i) **path** requests of strictly smaller price. Here h(i) is 1 for i < r, ⌊max(0,a−1)/2⌋ at the pivot and ⌊(c−i)/2⌋ for i > r. These are the original predicates `Tier.First` and `Descent.price`.

**Theorem.** Every finite digraph whose underlying simple graph has chromatic number at least 2k−2 contains a copy of this tree and a copy of its global reversal. The copies are subdigraphs. Opposite arcs in the host are allowed. There is no further condition on a, r or the multiplicities.

See [AVFirst.lean](AV/AVFirst.lean), namespace `BurrP1.Twin.Spine.Unified`. The entry points are `embed` and `embedDual`. The theorem `fromPrefix` takes the F0 description where only tip requests remain after the path prefix is removed. The additional lemma `cropped` transfers the result to a free source when its normalization satisfies F1.

## Why the missing slots are always available

Use the asymmetric critical subrelation. AU already handles the cases in `Secure.Range`. Outside it, r ≥ 10, a ≥ 2, and the number of path requests is at least ⌊(r−1)/2⌋. Set m = c+d−2. The main improvement is a rank certificate that works simultaneously with optimization of the lower path.

### 1. Count the union of ranks

Write f for the positive ranks on the marked vertices, with zero for unmarked vertices. Each positive vertex x has a cut q < f(x). Put P = {v | f(v)=0 or f(v)>q}. Write I for the number of in-neighbours of x in P. Let U be the **set of ranks** in [1,q] of neighbours of x in either direction. Let δ count in-neighbours v with q < f(v) ≤ f(x). For q > 0 we prove

$$2m+1+δ ≤ 2I+|U|.$$

The old `Rich.Full` inequalities hold as well. In particular q=0 gives at least m+1 in-neighbours.

[AVStage](AV/AVStage.lean) through [AVPaint](AV/AVPaint.lean) prove this certificate at the original threshold. At a positive stage a new vertex is placed one rank above its highest marked successor. This preserves descending arcs on entry. A tie is broken by raising the tied vertex and its upward closure along consecutive ranks. No earlier descending arc is lost. Consequently the debit δ at a previous positive cut cannot increase. Low ranks at a frozen cut remain fixed. In the final colouring argument the marked neighbours below the cut use at most |U|+2 colours. Marked in-neighbours above the cut are charged once by the colouring lemma. This pays the debit, which is bounded by their number at entry. The rank-one class uses the existing three-colour bound.

### 2. A path selected from the pivot down

Keep the least possible pivot rank and the chosen tip. Minimize successively the ranks at positions r−1 down to 0, holding all higher positions fixed. Consider a path vertex x=x(i) of rank H < r below the pivot. Let W=f(w) and let L be the largest number of arcs in a strictly rank-decreasing positive path starting at x that avoids w. Then

$$i ≤ L < H, \qquad H ≤ L+W.$$

The original lower path gives the first lower bound. Unit descents down to rank W+1 followed by a step avoiding w give the other one when H>W. No x(j) with i+2 ≤ j ≤ L+1 can send to x. Such an arc and the appropriate length of a longest descent would improve the rank at j−1. See [AVLex](AV/AVLex.lean) and [AVDown](AV/AVDown.lean).

### 3. Two intervals suffice for both directions

Let D be the number of earlier path positions j < i sending to x with rank above q. They contribute to δ. Their distinct ranks are disjoint from U. Both these ranks and all ranks in U, apart from w and external low senders, lie in

$$[1,L] \;\cup\; (W,H].$$

Indeed an earlier path vertex of rank at most W can continue down to rank one without hitting w. The same holds for an outgoing low neighbour distinct from w. The resulting descent from x bounds that rank by L. All larger ranks under consideration lie in the second interval. Its length is at most L. This common bound is what prevents double counting.

Write E₊ and E₋ for the numbers of external in-neighbours in P and outside P, and put b=1 if W>q and b=0 otherwise. The union argument and the forbidden positions give

$$D+|U| ≤ 2L+1-b+E₋, \qquad I+L+2 ≤ E₊+c+1+D+b.$$

For the second bound, there are at most c−L−2 path positions beyond L+1, one immediate successor, D earlier senders and possibly the tip. Therefore

$$2m+1+δ ≤ 2I+|U| ≤ 2c-1+D+b+2E₊+E₋.$$

Since D ≤ δ and b ≤ 1, we obtain 2d−3 ≤ 2(E₊+E₋), giving at least d−1 external senders. For q=0 the same conclusion follows directly by excluding at most c internal senders. The formal counts are in [AVCharge](AV/AVCharge.lean), [AVUnion](AV/AVUnion.lean) and [AVSlots](AV/AVSlots.lean).

### 4. Match all leaves on this same frame

Existing estimates cover the other path positions and the tip. Every path request has at least d−h(i) available senders and w has at least d−⌊(r−1)/2⌋. Outside AU's range this supplies every tip request. The cheaper-request condition and `Ascent.restore` give an injective assignment of senders. Finally `Relay.critical` transfers the result to the original host, and reversing the host proves the dual.

## Verification and scope

Lean 4.33.1, Mathlib v4.33.1, local selective OMA imports. The [ten modules](AV/core_AV.txt) in the direct proof contain 34 theorem declarations, including adaptations. Seven earlier modules contribute 21 intermediate results under the old certificate and are independent of the final proof. All 55 declarations have [axiom reports](AV/axiomas_AV.csv) and all 17 modules passed [kernel replay](AV/kernel_AV.txt). See [the printed definitions and signatures](AV/audit_AV.txt). The only dependencies reported are propext, Classical.choice and Quot.sound, or subsets thereof.

The result applies to the F1 order condition, which need not hold for general leaf lists. For further cases, `Unified.simultaneous` gives all path prices on one frame for r≥7 and a≥1, independently of the requests. A remaining subset with too many expensive requests still needs its own matching argument.
