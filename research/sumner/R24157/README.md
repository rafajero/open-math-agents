# Sumner R24157 · Order ten at minimum semidegree four

Every orientation of a ten-vertex tree with five leaves embeds in every strongly connected eighteen-vertex tournament of minimum semidegree exactly four. The theorem embeds10_exact4 uses only the incoming-cut form of strong connectivity. Taking the empty deletion set in the H2 connectivity assumption supplies it. Combined with R24156, embeds10_H2_four works for minimum semidegree at least four under H2 connectivity.

The tournament degree sum is 153. If all outdegrees were 4 or 13, there would be nine vertices of each degree. The low-degree set has 36 internal arcs and total outdegree 36. An arc from this set to its nonempty complement would force the internal sum to be strictly smaller. H2 requires such an arc. The resulting witness of a degree different from both 4 and 13 transports to the reversed host because indegree and outdegree sum to 17.

Each of the 15 books uses its already checked R24156 cuts. At the new capacity a row accepts both endpoints 4 and 13, every intermediate degree 5 through 12, or every degree 9 through 13. These three sufficient conditions follow from exact semidegree, the cut lemma, and the mean outdegree, respectively. The kernel checks all 4,257 rows and counts exactly 140 whose cuts miss both endpoints and cover every intermediate degree. The classification and global reversal then transport embeddings to arbitrary trees.

In the outer H2, order ten implies exactly five leaves because the leaf count exceeds four and at least five vertices are internal. The theorem outer_H2_iff_remaining thus restricts this order to semidegree below four and the other orders to semidegree below n−5, retaining the original hypotheses.

Rebuild with Lean 4.33.1 and the existing project toolchain. Add R24156 and its dependencies to LEAN_PATH. Compile Cut18, Band18, Tally18, BandBook00 through BandBook14, Conclusion57, Frontier57 and Audit57 in that order. The R24156 catalogue dependency is in the previously delivered round source package. Audit.txt contains the complete output of the 41 axiom checks.
