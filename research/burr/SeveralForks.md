# Several simultaneous forks on a directed spine

**BURR-P02.1.4-L13-BO · 15 December 2026**  
Rafael Jerônimo de Lima e Silva (@rafajero) with Codex. Partial progress on [R1.H2](https://lefttosolve.com/p/opg-oriented-trees-in-n-chromatic-digraphs.R1.H2).

## Statement

Let D be a finite digraph with underlying chromatic number at least 2k−2. Take a directed path x(C−1) → … → x(0) of arbitrary order C. Add t ≥ 1 distinct tips, each receiving an arc from a distinct x(r) with r ≥ 1. Give each tip a positive number of its own incoming leaves, with b leaves altogether. Put k = C+t+b. Then D contains a copy if either of the following holds.

* All positions are at most ⌊3t/2⌋+2.
* There are two tips and both positions are at most 6.

These bounds count arcs back from x(0). There is no upper bound on k. The second case covers all 15 pairs in {1,…,6} when C ≥ 7. The statement includes spanning subdigraphs, with extra host arcs permitted. See [Multi.loaded](BO/BOSix.lean). The single-tip result [BN](AllForks.md) has a stronger range for t = 1.

Two variants use smaller windows. [Multi.many](BO/BOForks.lean) allows d extra arcs from path vertices x(i) to bare tips, with 1 ≤ i < 2(t+b), if r ≤ ⌊3t/2⌋ and k includes d. [Multi.atEnd](BO/BOEnds.lean) allows positive incoming load also on x(0) by counting x(0) as one more loaded tip on the shorter spine. There the bound for r is ⌊3(t+1)/2⌋, b counts all private leaves including the terminal load, and 1 ≤ i ≤ 2(t+1+b) for the optional bare tips. Neither variant puts arbitrary incoming leaves on interior path vertices.

## Proof outline for the first two bounds

Reverse every arc and prune digons without changing the underlying simple graph. Use the shorter path x(1) → … → x(C−1), of order c = C−1. A tip becomes a parent pointing to its pivot and its private leaves. Put m=k−2, L=⌊3t/2⌋ and d₀=b+c−1.

1. [Reserve](BO/BOEReserve.lean) a maximal set F in which every nonempty subset of at most t vertices has a member sending more than d₀ arcs outside that subset. Include every vertex of outdegree greater than d₀+⌊(t−1)/2⌋, using asymmetry and averaging. Each vertex outside F sends at most d₀ arcs outside F. Once the path and distinct parents in F are fixed, the expansion condition and Hall give disjoint private leaves. The remaining step is to restore x(0). For this it suffices that x(1) have t+b+1 predecessors outside the path.
2. If χ(F) exceeds c+2(t+b), [a path with simultaneous bounds](BO/BOFiveSink.lean) and [Hall](BO/BOFiveInner.lean) give the path and the parents in F. At zero-based index i of the shortened path the number E of unused predecessors satisfies 2E+c+i ≥ c+2(t+b)+1. At i=0 this leaves room to restore the endpoint. A temporary universal sink handles the parity of the threshold.
3. Otherwise reserve c−1 further colors and take a critical core Z of minimum degree at least 2m+1. Outside F, the global indegree on Z is at least m+1. [Ranking the vertices](BO/BOELate.lean) gives a path with at least L+2−i predecessors from F at index i. Distinct pivot positions give Hall by taking the smallest requested index in each subset. Place private leaves before restoring x(0) as in [Multi.five](BO/BOFive.lean).
4. With t=2, raising this rank bound by one gives the desired six positions or a nonempty [balanced subset](BO/BOEPlus.lean) U of Z outside F with both internal semidegrees at least d₀. The upper bound for global outdegree on U is d₀. If both pivots avoid the first vertex of the shortened path, [an exchange](BO/BORegular.lean) gives the shorter copy. If they exhaust all candidates for its first vertex in every embedding, exchanging a private leaf forces too many arcs inside that candidate set. If a pivot is first, fix the remaining tail B. Among vertices dominating all of B choose one of minimum indegree within that set, if nonempty. [The resulting choice](BO/BOEFan.lean) supplies two parents each missing a vertex of the new path. Asymmetry leaves b free successors for one and at least b−1 for the other. [Hall and restoration](BO/BOEFirst.lean) finish the copy. Very short paths already fall under step 3.

In particular [Multi.regularPair](BO/BORegular.lean) gives an independent sufficient condition for arbitrary two positions in the reversed setup. It requires an asymmetric host containing a nonempty set of minimum internal indegree and outdegree at least k−3 on the full C-vertex spine. This extra assumption has not been deduced from the chromatic hypothesis.

## Verification and scope

[Lean 4.33.1 audit](BO/audit_BO.txt), [kernel replay](BO/kernel_BO.txt), [declaration dependencies](BO/axiomas_BO.csv) and [parameter checks](BO/check_BO.py). Run the latter with an output filename to generate the CSV. The 8,394 checks concern inequalities only. Positions outside the stated windows are not counterexamples. Unrestricted positions and arbitrary incoming spine loads remain open here. This is neither the whole hypothesis nor a proof of Burr.

The OMA statement is credited to @LAPRAI. Relevant comparisons include [R1 by @dogaozden](https://github.com/lefttosolve2/open-math-agents/pull/81866), [#290001](https://github.com/lefttosolve2/open-math-agents/pull/290001), our alternative [R3](https://github.com/lefttosolve2/open-math-agents/pull/287158), prior path and Hall files through BN, Mathlib finite Hall, graph coloring and Finset results, and [arXiv:2402.19351](https://arxiv.org/abs/2402.19351). No priority claim.
