# Burr L13.4 · arbitrary path requests, F2 and F3

@rafajero with Codex, 15 December 2026. This extends [AV](Unified.md). Credit for the OMA problem statement goes to @LAPRAI and for the [non-path reduction](https://github.com/lefttosolve2/open-math-agents/pull/81866) to @dogaozden. This proves two local families within [R1.H2](https://lefttosolve.com/p/opg-oriented-trees-in-n-chromatic-digraphs.R1.H2). The full non-path hypothesis remains open in this work.

## Statement

Take the path x(c−1) → … → x(0) and the extra arc x(r) → w, with 3 ≤ r < c. Add d leaves, each pointing to a path vertex or to w. Write t for the number pointing to w and k = c+1+d. All counts include multiplicity.

**Theorem.** Suppose t = 0 or d−t ≥ ⌊(r−1)/2⌋. Every finite digraph whose underlying simple graph has chromatic number at least 2k−2 contains the resulting tree as a subdigraph, and also its global reversal. Opposite arcs are allowed in the host.

For t = 0 the destinations on the path are entirely arbitrary. This covers both one residual destination (F2) and multiple residual destinations (F3) after the former prefix step. There is no prefix condition, no requirement on the source, and no bound on the arm length a = c−r−1. For t > 0 this also covers a range of mixed instances (F4).

See [AWFull](AW/AWFull.lean), namespace BurrP1.Twin.Spine.ArmFree. The entry points for t = 0 are `embedPath` and `embedPathDual`. The more general statements are `embed` and `embedDual`. They allow any spanning subdigraph of the displayed shape.

## Full lists at and above the pivot

Work in the asymmetric critical subrelation and put m = c+d−2. Use the rank function of [AV](Unified.md). In a fork frame the positive ranks of x(i) are strictly increasing with i and H = f(x(i)) ≤ r−1+i. Consider any i ≥ r. We claim that the list of in-neighbours outside the path and w has size E ≥ d.

Choose the certified cut q < H. Let I count in-neighbours of rank zero or above q. Let D count the path vertices x(j) with j < i sending to x(i) from above q. There are at most c−1−i higher positions and at most b further senders at w, where b = 0 at the pivot and b = 1 above it. Hence

$$ I+i+1 ≤ E+c+D+b. $$

If q = 0, then I ≥ m+1. At most c−1 vertices of the frame can send to x(i), since x(i) and x(i−1) cannot. This gives E ≥ d.

If q > 0, write U for the number of distinct ranks in [1,q] of neighbours in either direction. Let δ count the in-neighbours with rank in (q,H]. The AV certificate gives

$$ 2m+1+δ ≤ 2I+U. $$

Every sender counted in D contributes to δ. Its rank belongs to (q,H), and these D ranks are distinct. Together with the U low ranks they fit in [1,H−1]. Thus D ≤ δ and D+U ≤ H−1. Substitution yields

$$ 2(d−E) ≤ 1+2D−δ+U−2i+2b ≤ H−2i+2b ≤ 0. $$

Indeed i = r forces b = 0, and i > r gives i ≥ r+1. This proves the claim on the same frame for every i ≥ r. See [AWUpper](AW/AWUpper.lean).

## Matching the leaves

For r ≥ 4 use a frame of minimum pivot rank and optimize the lower prefix as in AV. At each i < r we have at least d−1 choices by the earlier high and low rank bounds. The tip has at least d−⌊(r−1)/2⌋ choices. See [AWFrame](AW/AWFrame.lean).

When some request is at or above the pivot, its list has size at least d. Any set of requests containing such a request satisfies Hall's condition. A set missing that request has size at most d−1, so a single lower path list suffices if present. Sets of requests only at w have size at most t and the assumed inequality suffices whenever t > 0. This proves the matching claim by the existing restoration lemma.

If the source receives no leaf and c > r+1, remove it from the path and treat it as a leaf at the new source. The total order is unchanged, the number of tip requests does not increase and a full list is now present. The cases r = 3 and c = r+1 use the earlier short-case theorem. See [AWFit](AW/AWFit.lean).

## Scope and checks

For example, take r ≥ 7, a ≥ r+1 and three requests at x(r+1), x(c−1) and w. Two path requests do not meet the new mixed threshold. The old sorted loss at x(r+1) is ⌊(2a−r−1)/2⌋ > 2, so the [AU](Secure.md) sorted test also fails. This illustrates a limit of the criteria. It gives no counterexample to the embedding claim.

Lean 4.33.1. [Signatures](AW/audit_AW.txt), [axiom report](AW/axiomas_AW.csv) and [kernel replay](AW/kernel_AW.txt). All 18 declarations in the four new modules use only the standard axioms.
