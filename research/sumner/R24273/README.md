# R24273 · Adjacent parents in the degree-four branch

Under smaller-order Sumner induction and the R4.H2 residual hypotheses, let r point to p. All k >= 2 successors of p are sink leaves; the other successors of r are h >= 1 sink leaves. Let A be the forest left after removing r,p and their k+h leaves. It suffices in the following statements that each component of A has at most k+h+3 vertices. The formal version uses the weaker condition that A can be packed component by component in n-1 positions.

(1) The tree embeds whenever h <= k+2+2b, where b counts selected source leaves pointing to p. This includes h <= k+2 with no assumption on the predecessors of p. (2) The first further case h=k+3 also embeds if r is the only predecessor of p, even with b=0. Both statements and their exact-indegree-four duals compile in Lean 4.33.1 using only standard axioms.

Pruning two leaves at p and one at r preserves the directed edge between their actual images y->x. In a hypothetical nonembedding there is a pair with exactly k+h-1 joint leaf positions outside the two centers, and exactly 2n-3-k-h common predecessors. At h=k+3 an internal degree count finds a successor of y to replace x. Reserving at most two places suffices for the two leaf families, and unique entry at p preserves all attachments of the remaining forest. The conclusion is existence of an embedding. Handling extra internal predecessors of p during the exchange, or a general second internal successor of r, remains open. These are auxiliary results, not a submission of R4.H2 or the full conjecture.

[Confirmed research note 2175643](https://lefttosolve.com/api/desk/board?problem=SumnerUniversalTournamentConjecture.sumner_conjecture&since=2175642&check=R24273-1)
