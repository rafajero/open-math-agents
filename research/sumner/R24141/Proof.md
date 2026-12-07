# Seven leaves with three parents in one orientation and four in the other

Let D be an oriented tree on n vertices with seven leaves at distinct parents, and let G be a tournament on 2n−2 vertices with minimum semidegree at least n−5. Assume n+4≤21 as in H2. Write m=n−7 for the core order. Distinct parents give 7≤m≤10 and 14≤n≤17. In the 3+4 orientation profile D embeds in G.

This is a written proof of the stated subclass. The source files check the path, uniqueness and extension lemmas with Lean 4.33.1. They do not yet combine them into the project's declaration of Embeds D G.

## What Hall requires

A host vertex of degree at least n−1 in a leaf's direction protects its parent. At most m−1 neighbors are already in the embedded core, leaving at least seven candidates for that leaf. Let H be the vertices of such high degree in the majority direction, and J those of high degree in the minority direction. They cover the tournament because each pair of in- and outdegrees sums to 2n−3.

The R24140 count gives the following alternative. Two protected minority parents rule out every Hall failure. With two protected majority parents a failure can only consist of five leaves (all three minority, two majority) with at most four candidates altogether. Each of the three minority parents then has at most one opposite-direction neighbor in the used core: writing h for its opposite-direction degree there, its number of outside candidates is at least (n−5)−(m−1−h)=3+h. Sum over their internal triple. Its three arcs force each of the three bounds h≤1 to be an equality, all within the triple. Hence the triple is cyclic and uniform toward the remaining core. Each of its three outside candidate sets has at least four vertices and they are contained in the same union of size at most four. They coincide. Thus the three images comprise a cyclic module of the whole tournament.

## The majority-direction construction

Suppose |H|≥10. Among four marked parents in a tree on at most ten vertices there are two at distance at most four. Otherwise the four closed balls of radius two are disjoint, and each contains at least three vertices along a path to another mark. That would require twelve vertices.

Embed the connecting path in H. For five vertices use safeFiveOfTen. Its ordered path matches all four required edge directions, with a middle triple that does not form a cyclic module in G. Importantly, its relation is evaluated on the whole ambient type. For a shorter path, pad its orientation arbitrarily and take the required prefix. Its internal vertices contain at most two of the three minority parents.

For completeness, the five-vertex construction centers the path at a vertex with two available neighbors on one side and three disjoint available neighbors on the other, in the two prescribed directions. At most 2k+1 vertices of a tournament have outdegree at most k, by summing the internal arcs of their set. The same holds for indegree. If both sides ask for the same direction, ten vertices supply a vertex of degree at least five in it. If they ask for opposite directions, the vertices failing the two lower bounds belong to sets of size at most three and five respectively. Order the two left neighbors to match the first edge. Once the left internal vertex and the center are chosen, at most one vertex completes their cyclic module. Indeed any other third vertex lies outside the first module and sees the pair uniformly, whereas a cyclic completion distinguishes the pair. Choose two of the three right neighbors avoiding that vertex and order them to match the last edge.

Regrow the core from the embedded path, maintaining both protected images. Add each new vertex along the unique edge to the connected part already embedded. At every insertion at least (n−5)−(m−1)=3 neighbors of the required direction remain unused. When inserting the last of the three minority parents, exclude the unique possible completion of the other two images, if it exists. If all three are already on the starting path, they comprise its safe middle triple. Thus the final core has two protected majority parents and cannot exhibit the only Hall obstruction. A matching embeds all seven leaves.

The same regrowth preserves two preassigned anchor images whenever their existing connecting path contains at most two minority parents, or already has a safe minority triple. The general existence proof chooses the pair and its path. It does not assert repair with every preassigned pair of images.

## The remaining host tournaments

If |H|≤9, the other direction has |J|≥2n−2−9≥17. Among the three minority parents two lie at distance at most six. Otherwise three disjoint closed balls of radius three contain at least twelve vertices. Embed their connecting path in J using sevenOfSixteen, padding shorter paths. Here one needs no restriction on the central triple.

For that path lemma, use a center with two disjoint pools of four neighbors in the required directions. For equal directions, sixteen vertices yield a vertex of degree at least eight in that direction. For opposite directions each set of vertices with degree below four has size at most seven. In each pool any desired three-vertex oriented path exists: among four vertices, one fixed vertex has two neighbors in a common direction, giving a transitive triple; that triple realizes any pattern on three vertices. Use one such arm on either side of the center. The formal finite check in Minority.lean covers the 64 four-vertex tournaments and four arm patterns. Regrow the rest of the core greedily. Both minority parents are protected, so Hall gives the embedding.

## Audit and reproduction

Use the unchanged ../R24140/Seven.lean, Git blob c9e3c642c786e029ccdbb6b8b6876f1bfde725d0. Put its compiled Seven.olean on LEAN_PATH and compile Repair.lean, Pivots.lean and Minority.lean in that order. The separate audit records all four original declarations and seven additional public declarations. The fixed_example.py check uses ../R24140/examples.json. In its two-majority example, replacing just the image of parent 0 by vertex 11 and keeping anchors 5 and 6 gives the complete injection [11,1,2,3,4,5,6,0,7,8,9,10,13,16]. Each directed tree edge and injectivity are checked directly.
