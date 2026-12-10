# R24276 · Two sink leaves at a degree-four pivot

Let (D) be an oriented tree of order (n ≥ 4), and let (G) be a tournament on (2n-2) vertices. Assume Sumner's embedding statement for all smaller orders. Fix (v) with four outgoing neighbors. Write (Q) for these four neighbors and (I) for the incoming neighbors of (v). Call the members of (Q) colors.

## A virtual source gives a sufficient condition

Remove two sink leaves with distinct parents from (D), obtaining (F). Assume the sink-absorption exclusion from R4.H2. If every source of (F) has outdegree at most (t), each member of (I) beats at most (d) colors, and (td ≤ 2), then (D) embeds in (G) with a sink leaf at (v). This applies at arbitrary order under the stated induction hypothesis.

Give (I) an extra vertex that sends an arc to every member of (I). This tournament has the size required by induction for (F). If no sink leaf can be placed at (v), the virtual vertex must be used. Its preimage is a source of (F). Among the colors, at most one can replace it while preserving its outgoing tree arcs. The actual images of its children must therefore beat at least three colors between them. Their number of colors is at most (td), giving the criterion above.

## Two deletions of the host

In a counterexample with a sink leaf, (Q) contains a directed triangle (a → b → c → a), where the only wins of (a) and (b) within (Q) are against (b) and (c), respectively. Delete ({v,a,b}) or ({v,b,c}). Each resulting tournament of order (2n-5) simultaneously avoids every tree obtained by pruning one sink leaf. Their intersection, of order (2n-6), admits every two-sink-leaf pruning. In every such copy, even for sibling leaves, the fourth color is occupied and both parent images beat it. The only unused successor of either parent is (v).

The general case in which the source's children collectively beat at least three colors remains open. The auxiliary statements `two_rigid_deletions`, `counterexample_forces_double_lock`, `VirtualSource.obstruction` and `pins_of_source_width` compiled in Lean 4.33.1. Their axiom reports contain only `propext`, `Classical.choice` and `Quot.sound`.
