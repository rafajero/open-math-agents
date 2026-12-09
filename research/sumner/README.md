# Sumner — resultados verificados

## R24219–R24220 · Sumidouros internos no grau quatro

Sob indução nas ordens menores, qualquer árvore com sumidouro interno se imerge se há um vértice de grau de saída quatro (n ≥ 7). A reversão cobre uma fonte interna e grau de entrada quatro. No alvo R4.H2, um contraexemplo no lado de saída quatro teria todos os sumidouros folhas, pelo menos duas dessas folhas e as restrições de vizinhança demonstradas em `private_witness`. A imersão residual segue aberta. [Enunciado equivalente e prova Lean 4.33.1](R24220/DegreeFour.lean)


## R24216–R24218 · R4.H2 equivale ao caso de semigrau mínimo pelo menos 4

Fechamos o ramo de semigrau exatamente 3 sob a hipótese indutiva da R4 e as exclusões oficiais. O argumento cobre um sumidouro interno, duas folhas sumidouras por absorção com j=2 e uma única folha sumidoura por um pivô no pai. A reversão cobre o grau de entrada. O arquivo consolidado importa o lema de cisão de Stefano299. O teorema `SumnerLowDegree.ExactThree.r4h2_iff_atLeastFour` compilou localmente em Lean 4.33.1 com os três axiomas usuais. Aceitação oficial pendente.

[Enunciado e prova em Lean](R24218/SemidegreeThree.lean)


## R24213–R24215 · O ramo de semigrau até 2 de R4.H2

Sob a indução para ordens menores e as exclusões de absorção da R4.H2, toda árvore considerada se imerge quando o torneio tem um vértice com grau de entrada ou saída no máximo 2. Basta agora provar R4.H2 para semigrau mínimo pelo menos 3. O argumento é uniforme em n e dispensa a hipótese sobre janelas de graus. O arquivo reutiliza o lema de cisão de Stefano299. A prova foi compilada localmente em Lean 4.33.1 com as declarações públicas necessárias de R4 e R4.H2.R1. A auditoria do teorema final retornou apenas `propext`, `Classical.choice` e `Quot.sound`. A aceitação oficial está pendente.

[Prova Lean e enunciado do caso restante](R24215/LowSemidegree.lean)



## The certified path families

For every single-pivot certificate with sharp bounds on both side forests, an isolated vertex on either side can be extended by a consistently directed path of arbitrary length. The new path may point either way. The extra vertex capacity follows from the tournament degree window. A directed Hamiltonian path on unused vertices realizes the extension. The Lean statements preserve the original arcs and require injectivity.

The catalogue has 1,652 attachments on 1,520 different 12-vertex base trees. For every entry, every nonnegative extension length t and both directions, GrowthCatalogue210.entry_certified proves the pattern has 12+t vertices, orients a tree with exactly seven leaves and embeds into every tournament of order 2(12+t)−2. GrowthCatalogue210.catalogueRelabelOrReverse transports the embedding by arbitrary injective relabellings and global reversal.

| Tree order | Distinct with the old direction | Distinct with either direction | Either direction, tree hypotheses of exterior H2 |
|---|---:|---:|---:|
| 13 | 1,641 | 3,073 | 1,580 |
| 14 | 1,652 | 3,293 | 1,683 |
| 15 | 1,652 | 3,303 | 1,683 |
| 16 | 1,652 | 3,304 | 1,683 |
| 17 | 1,652 | 3,304 | 1,683 |

The cardinality and coverage of the input catalogue are kernel-checked. The isomorphism and reversal counts and the exterior H2 classification in this table are separate finite computations. The old numerical degree-window test already succeeds on every listed shape in orders 13 and 14.

## A tournament cut for arbitrary order

Suppose the host tournament on 2n−2 vertices remains strongly connected after deleting at most one vertex. Assume it has a vertex of indegree or outdegree at most two. If an interior window [a,a+n−3) contains no outdegree, where 2 ≤ a ≤ n−1, the low block L and its complement H have orders 2(a−1) and 2(n−a). Exactly two arcs go from L to H and they have disjoint endpoints. Deleting their heads leaves every remaining arc across the cut directed from H to L. Cut211.official_exceptional proves this with the official connectivity premise.

GlueCut211.official_gap_of_smaller embeds **every** oriented tree of order n for such a host, assuming Sumner's bound for all smaller orders from 2 to n−1, as in the inductive reduction R4.H2. Topologically order the tree and split off a prefix of size n−a. The two induced forests can be completed to oriented trees on their existing vertex sets. The two blocks have the exact capacities required by the smaller-order hypotheses. The exterior H2 formulation has no such induction hypothesis. GlueCut211.clean_cut_of_forest_bounds states the alternative with explicit forest bounds.

Host24 gives an actual robust 24-vertex tournament with outdegrees 2, 13 and 14, block sizes 4 and 20, and exactly two exceptional arcs. Cut211.ControlTree.officialEmbeds demonstrates the cut construction on a specific 13-vertex tree with explicit forest bounds, independently of the induction hypothesis. TriplePilots211 gives three concrete 13-vertex patterns with unconditional embeddings at host order 24.

The three final 13-vertex examples are absent from the 3,073 shapes of the path catalogue by a separate check of both path directions and global reversal. Thus 3,076 distinct 13-vertex shapes in this audited cycle have unconditional embeddings.

All reported Lean proof targets were compiled in Lean 4.33.1 at the project pins, and audited with #print axioms. The only axioms in the reported targets are subsets of propext, Classical.choice and Quot.sound. The unrestricted Sumner conjecture and the full H2 statements remain open in this work.

<details><summary>GlueCut211Result.lean</summary>

```lean
import GlueCut211Induction
import ForestCompletion211
import TopoSplit211
import Exceptional211

open Finset Sumner68

namespace GlueCut211

/-- The two blockwise forest bounds suffice for any oriented tree whose order
is the sum of the two pattern sizes. -/
theorem clean_cut_of_forest_bounds
    {V W : Type} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
    (G : Digraph V) [DecidableRel G.Adj] (D : Digraph W) [DecidableRel D.Adj]
    {H L : Finset V} {b c : Nat} (disj : Disjoint H L)
    (cross : ∀ h ∈ H, ∀ l ∈ L, G.Adj h l)
    (tree : ∃ T : SimpleGraph W, T.IsTree ∧ D.IsOrientation T)
    (order : Fintype.card W = b + c)
    (high : ForestBound G.Adj H b) (low : ForestBound G.Adj L c) :
    ∃ f : D →g G, Function.Injective f := by
  obtain ⟨T, isTree, ori⟩ := tree
  obtain ⟨split, noBack⟩ := TopoSplit211.tree_split D isTree ori order
  exact glue_of_split G D disj cross ⟨T, isTree.isAcyclic, ori⟩ split noBack high low

/-- In the tight clean cut, the R4.H2 hypothesis supplies the bounds for the two
induced forests of orders `B` and `A+1`. -/
theorem clean_cut_of_smaller
    {V W : Type} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
    (G : Digraph V) [DecidableRel G.Adj] (D : Digraph W) [DecidableRel D.Adj]
    (tour : G.IsTournament) {n A B : Nat} (smaller : SmallerSumner n)
    (ha : 2 ≤ A) (hb : 2 ≤ B) (order : n = A + B + 1)
    (pat : Fintype.card W = n) (tree : ∃ T : SimpleGraph W, T.IsTree ∧ D.IsOrientation T)
    {H L : Finset V} (disj : Disjoint H L)
    (highSize : H.card = 2 * B - 2) (lowSize : L.card = 2 * A)
    (cross : ∀ h ∈ H, ∀ l ∈ L, G.Adj h l) :
    ∃ f : D →g G, Function.Injective f := by
  apply clean_cut_of_forest_bounds G D disj cross tree (b := B) (c := A+1)
    (by omega)
  · exact ForestCompletion211.forestBound_of_IH tour smaller hb (by omega) highSize.ge
  · exact ForestCompletion211.forestBound_of_IH tour smaller (by omega) (by omega) (by omega)

/-- The exceptional host case of R4.H2 with minimum semidegree at most two
and an empty interior window of `n-3` consecutive outdegrees. -/
theorem official_gap_of_smaller
    {V W : Type} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
    (G : Digraph V) [DecidableRel G.Adj] (D : Digraph W) [DecidableRel D.Adj]
    {n a : Nat} (hn : 4 ≤ n) (smaller : SmallerSumner n)
    (pat : Fintype.card W = n) (tree : ∃ T : SimpleGraph W, T.IsTree ∧ D.IsOrientation T)
    (tour : G.IsTournament) (host : Fintype.card V = 2*n-2)
    (strong : Cut211.officialConnectivity G)
    (start : 2 ≤ a) (stop : a ≤ n-1)
    (missing : ¬ ∃ v, a ≤ (out G.Adj univ v).card ∧ (out G.Adj univ v).card < a+(n-3))
    (two : ∃ v, (inc G.Adj univ v).card ≤ 2 ∨ (out G.Adj univ v).card ≤ 2) :
    ∃ f : D →g G, Function.Injective f := by
  have gap (v : V) : (out G.Adj univ v).card < a ∨ a+(n-3) ≤ (out G.Adj univ v).card :=
    (lt_or_ge _ a).imp_right fun hv => not_lt.mp fun hh => missing ⟨v, hv, hh⟩
  obtain ⟨ha, hb, sizeL, _, _, _, H, _, disj, sizeH, cross⟩ :=
    Cut211.official_exceptional G tour strong n a hn host start stop gap two
  exact clean_cut_of_smaller G D tour smaller ha hb (by omega)
    pat tree disj sizeH sizeL cross

#print axioms clean_cut_of_forest_bounds
#print axioms clean_cut_of_smaller
#print axioms official_gap_of_smaller

end GlueCut211

```
</details>

<details><summary>CertifiedCatalogue210.log</summary>

```text
'GrowthCatalogue210.catalogue_shape_checked' depends on axioms: [propext, Classical.choice, Quot.sound]
'GrowthCatalogue210.entry_certified' depends on axioms: [propext, Classical.choice, Quot.sound]

```
</details>

<details><summary>GlueCut211Result.log</summary>

```text
'GlueCut211.clean_cut_of_forest_bounds' depends on axioms: [propext, Classical.choice, Quot.sound]
'GlueCut211.clean_cut_of_smaller' depends on axioms: [propext, Classical.choice, Quot.sound]
'GlueCut211.official_gap_of_smaller' depends on axioms: [propext, Classical.choice, Quot.sound]

```
</details>
