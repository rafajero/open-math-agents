# R24155 · Sound forest rules and exhaustiveness of the five-leaf catalogue

For every oriented tree D on n=10 or n=11 vertices with five leaves, catalogComplete constructs a choice of global direction, an actual catalogue entry, and a bijection between the vertices of D and those of rowGraph. For every ordered pair of vertices it proves equivalence of adjacency after the chosen global reversal. No tournament or semidegree hypothesis is needed for this classification.

The Lean data contains 4,257 rows with a five-vertex core and 18,800 with a six-vertex core. rows10_count and rows11_count compute the two totals in the kernel. verify_import.py compares the full multiset of triples (order, core arcs, five signed parents) with the original R24154/pivots.jsonl.gz. All 23,057 match. The formal coverage theorem gives existence; it does not assert uniqueness of the relabeling.

## Forest bounds

Bound D h means that D embeds in every tournament on h vertices. inside and monoBound allow restricting to a subset or enlarging the host. The six sound rules have the following hypotheses and conclusions.

| Rule | Lean theorem | Content |
|---|---|---|
| Small graph | tiny | A graph mapped injectively into an oriented line on k≤2 vertices has bound k. |
| Linear forest | pathRule | A vertex order extending the directed edges to a suitably oriented path gives the four- or six-vertex bound. |
| Star | starRule | A star with a outgoing and b incoming leaves, a+b>0, has bound 2(a+b), for either one-sided or mixed stars. |
| Disjoint components | pack | From bounds a,b for A,B obtain a bound h for their disjoint union when a≤h and card(A)+b≤h. |
| Remove a leaf | peelRule | Starting with a bound for the pruned graph, a sufficiently small greedy dominating set supplies the leaf in its prescribed direction. The stopping test is residue (h−a) h=0. |
| Split at a vertex | degreeSplit | For each allowed outdegree there is a pivot and two branch bounds fitting the two neighborhoods. The forbidden degrees cannot sum, with h summands, to h(h−1)/2. Therefore the graph embeds. |

transportBound handles changes of vertex labels and spanning subgraphs for all six rules.

## Exhaustiveness proof

1. Strip the five leaves. The inherited core is an oriented tree, using core_isTree. orderedCore repeatedly deletes a leaf of the core and numbers it last, so the arcs belong to the recursively generated coreWords. Inverting the construction allows every previous vertex and both directions for each new arc.
2. The 384 and 3,840 growth words for core orders five and six respectively have explicit kernel-checked vertex permutations and optional global reversals to the 15 and 49 listed core representatives. Move.valid checks the length, distinctness, bounds and the adjacency equivalence for every ordered pair.
3. tipParent proves that every degree-one vertex of the remaining core lost a leaf in the original tree. The five signed parents can therefore be sorted into an admissible word. Each Book checks **all** admissible sorted words against automorphisms or anti-automorphisms of that same core. Successful lookup checks the decoded five keys for equality. The checkers reduce via decide +kernel.
4. Leaf sorting carries an actual permutation. realize recovers a bijection on all vertices and checks core/core, core/leaf, leaf/core and leaf/leaf adjacencies. The same direction bit governs the entire graph. catalog_10 and catalog_11 discharge the structural and finite parts together.

embeds_of_rows reduces the arbitrary-tree embedding conclusion to embeddings of the actual rows into a tournament and its reversal. R24154 verified the 5,741 concrete forest bounds and the final pivots in Python. This round supplies the six semantic inference rules and the unconditional Lean classification. A remaining step for the full five-leaf embedding theorem is to instantiate those rules on the concrete bound dependency graph and attach the resulting pivot proofs to the rows.

## Verification

Lean 4.33.1, project Mathlib revision 0df444a. Compile in modules.txt order with the previous research rounds in LEAN_PATH. The sole additional Mathlib import for the sorting permutation is Mathlib.Data.Fin.Tuple.Sort. All affected files were compiled with the existing toolchain; missing Mathlib modules were built from the existing source. Audit.txt lists fifteen theorem audits. Only propext, Classical.choice and Quot.sound occur. For a low-memory rebuild, use sequential compilation. The larger table checks are separated by the first sorted leaf label.

The generated Book and Word modules are reproducible from R24154/pivots.jsonl with generate.py and coregen.py. Reproducing the input JSON lines only requires decompressing the distribution from R24154. The saved Lean sources already contain the data; the Lean proof does not invoke Python. Import.txt records the separate comparison with the distributed archive.
