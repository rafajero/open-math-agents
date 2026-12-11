# R24278 — Binary source in the degree-four branch

This is a conditional extension criterion for Sumner R4.H2. The general degree-four branch and the binary-source case remain open.

Let D be an oriented tree of order n ≥ 5 and G a tournament of order 2n−2. Assume Sumner for smaller orders. Remove two sink leaves with a common parent p and write F for the remaining tree. Let v be a pivot, Q its out-neighbors and I its in-neighbors. A virtual copy maps a selected source u of F to v and every other retained vertex into I, with the arcs at v reversed to make v a source. The source u has exactly two distinct children y,z.

## Extension criterion

Suppose C⊆V(F) contains u, excludes p, and every edge crossing from C to F−C is oriented from C to p. If |C|≤⌊(n+2)/2⌋ and a virtual copy f satisfies

N⁺(f(y))∩Q ∪ N⁺(f(z))∩Q ≠ Q,

then D embeds in G. A color omitted by both masks dominates both images and repairs u. The nonembedding assumption forces a reserve of n−1 vertices pointing to f(p). Recycling a boundary image adds one position. Re-embedding C frees the repaired source position for one of the two sink leaves. This criterion itself works with any number of colors, provided the indicated virtual copy exists.

The helper `pool_from_compatible_color` constructs the reserve for any source degree, whenever one color is compatible with all outgoing arcs. It requires a retained predecessor of p. The boundary condition on nonempty C supplies that predecessor in the extension theorem.

## Necessary condition for a binary obstruction

For |Q|=4, the prescribed-copy theorem of R24277 supplies a virtual copy with u at v and any selected t∈I omitted. If D fails to embed and the region C satisfies the preceding conditions, there is such a copy in which

- the images of y and z together beat every color in Q,
- the same pair together beats every unused vertex of I,
- at most n−5 vertices of I beat both images.

All three assertions concern the same copy and the same pair. The last statement uses y≠z explicitly. No upper bound on color width is assumed in these theorems.

## Remaining obstruction

Width at most three for each child does not imply a common repairing color. On Q={0,1,2,3}, the masks {0,1,2} and {0,1,3} have width three and union Q. Their repairing lists {3} and {2} are disjoint. This local set example does not supply a counterexample to Sumner. A new embedding change or structural argument is needed to force the two repairing lists to intersect while preserving the incoming region.

## Verification and provenance

`BinarySource.lean` contains seven audited lemmas, including one private helper. All compile in Lean 4.33.1, commit 819816b2, with Mathlib v4.33.1. `#print axioms` reports only propext, Classical.choice and Quot.sound. There is no sorryAx or project axiom in these results. The source imports R24277/RecycledBranch and its existing dependency chain. The selected build checked 188 modules, including the new module.

Planning and mathematical review used Astra 6.2 High. Implementation and compilation used one Sol 6.2 High executor. Neither role escalated effort and no extra agent was used. Token consumption was not measured. The environment and selective cache had to be restored.

The official R4.H2 brief and the main problem were checked in the live browser on 11 December 2026 and still listed as open. Relevant earlier sources include R24277/RemotePool, RecycledBranch, PrescribedCut and IncomingSources. No new Left to Solve note or official proof submission was sent in this pass. The conditional result is recorded here for a later consolidated contribution.
