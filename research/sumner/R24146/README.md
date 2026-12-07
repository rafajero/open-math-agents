# Six leaves with distinct parents

For an oriented tree D of order n with six leaves, at most one leaf per parent, core size at least two, and n+4 ≤ 3k, embeds_distinct_six proves the official Embeds D G predicate for every tournament G of order 2n−2 and minimum semidegree at least n−5. The six distinct parents and the order bound force core size 6, 7 or 8. The proof applies without the other structural assumptions of outer H2.

## Hall witnesses and selection of the core

After anchoring one leaf parent at signed degree at least n−1, a deficient set has size four or five. After two different anchors it is exactly the four other leaves. This follows from the per-sign capacity in readObstruction and injectivity of the parent map.

* For 0+6 and 1+5, choose an anchor leaving five leaves of the same sign. A deficient four-set violates capacity. A deficient five-set forces its five images to form a homogeneous regular subtournament. The existing regrowFive construction avoids this for the marked five parents.
* For 3+3 one of the two high-degree classes has at least ten vertices. Two of its three marked parents have distance at most four in a core of order at most eight. Embed a suitable path and extend while avoiding a cyclic module on the other three parents. Hall failure on the four remaining leaves would force precisely that module.
* For 2+4, first consider the four-parent sign. If its high-degree class has at least six vertices, choose two marked parents at distance at most four. Every tournament on six vertices contains each orientation of a five-vertex path. Use this to place the connecting path in the class. For the other two majority parents, either a third parent was protected on the path, or extend the core to avoid an arc between their images with no directed two-edge detour. The homogeneous same-sign pair in a deficient four-set would force exactly such an arc (in the signed tournament). If the high-degree class has at most five vertices, the other class has at least 3m−3. El Sahili places the whole m-vertex core there. All minority parents are protected and capacity excludes the homogeneous four-set.

Routes.lean contains finite path witnesses on six labeled vertices. For each of the sixteen direction strings, the kernel checks a disjunction over candidate injective paths for all assignments to the fifteen tournament edges. The general result finiteRoute transfers it to an arbitrary tournament on Fin 6. No native decision axiom is used. These finite certificates concern paths only.

## Validation and dependencies

Use Lean 4.33.1 and Mathlib 0df444a with the project modules imported by R24142–R24145. Put their compiled directories, the official reduction and the El Sahili port on LEAN_PATH. In this directory compile the following modules with lean -o MODULE.olean MODULE.lean, in order.

1. SixHall, Routes
2. BalancedSeed, GrowPairSix, MajorSeed
3. SixMiddle, SixSelect, SixConclusion, SixFrontier, Audit46

Audit.txt records the axioms of the fifteen structural and embedding declarations and the sixteen path certificates. SixFrontier composes with R24145. Its antecedent still includes five leaves, six leaves with a repeated parent, or lower semidegree, all subject to the official H2 hypotheses.
