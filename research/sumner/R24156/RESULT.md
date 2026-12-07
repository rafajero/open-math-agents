# Sumner R24156 · The five-leaf semidegree branch

For n = 10 or 11, every oriented n-vertex tree with exactly five leaves embeds in every tournament of order 2n−2 whose minimum indegree and outdegree are at least n−5. The two Lean statements are Sumner.Round56.embeds10 and Sumner.Round56.embeds11.

The six rules of R24155 yield 5,741 individual forest bounds. The 4,257 representatives at order ten and 18,800 at order eleven use 46,168 certified pivot choices. At each cut, unique vertex labels identify a root and inject the two remaining forests into the incoming and outgoing neighborhoods. A check over the core arcs and the five incident leaf arcs verifies the orientation. Catalogue coverage transfers the conclusion to every tree, including a global reversal.

Combining these results with the earlier reductions gives Sumner.Round56.outer_H2_iff_low. Under precisely the other hypotheses of the outer H2, proving the embedding for tournaments of minimum semidegree strictly below n−5 is equivalent to proving H2. This remaining implication is open in this work.

All 5,741 forest bounds, all 64 table statements, and 11 supporting or concluding statements were audited under Lean 4.33.1. The only axioms reported were propext, Classical.choice, and Quot.sound.

For the next band, an independent finite screen reused the same pivots at exact semidegree n−6. The only degrees left on the 140 residual order-ten rows are 4 and 13. A host with just these outdegrees would have nine vertices of each degree and no arc from the low-degree set to the high-degree set, which contradicts strong connectivity. The 397 residual order-eleven rows leave degrees 5 and 14. That pattern requires ten vertices in each degree class, with exactly five arcs from the low-degree class to the high-degree class. These next-band observations are separate from the audited theorems.
