import Branches

/-!
# Connectivity after removing terminal pairs
LKS-21, @rafajero with Codex. This proves the connectivity assumption
used in Spider.md §1 by deleting leaves in two successive layers.
-/

open SimpleGraph Finset LKS_H2
namespace LKS.Pruned

/-- Connectivity of the induced subgraph expressed by cuts. -/
def ConnectedOn {n : ℕ} (G : SimpleGraph (Fin n)) (K : Finset (Fin n)) : Prop :=
  K.Nonempty ∧ ∀ U ⊆ K, U.Nonempty → ¬ K ⊆ U → ∃ i ∈ U, ∃ j ∈ K, j ∉ U ∧ G.Adj i j

/-- If every vertex deleted from D has at most one neighbor in D,
any nonempty remainder K is still connected. This argument also applies to graphs with cycles. -/
theorem peel {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {D K : Finset (Fin n)} (sub : K ⊆ D) (kn : K.Nonempty) (full : ConnectedOn G D)
    (small : ∀ i ∈ D, i ∉ K → degIn G D i ≤ 1) :
    ConnectedOn G K := by
  classical
  refine ⟨kn,?_⟩
  intro U uk un miss
  let V := U ∪ ((D \ K).filter fun j => ∃ i ∈ U, G.Adj i j)
  have uv : U ⊆ V := subset_union_left
  have vd : V ⊆ D := union_subset (uk.trans sub) ((filter_subset _ _).trans sdiff_subset)
  have cut : ¬ D ⊆ V := by
    intro all
    apply miss
    intro i ik
    exact (mem_union.mp (all (sub ik))).resolve_right
      (fun h => (mem_sdiff.mp (mem_filter.mp h).1).2 ik)
  obtain ⟨i,iv,j,jd,jv,ij⟩ := full.2 V vd (un.mono uv) cut
  rcases mem_union.mp iv with iu | out
  · have jk : j ∈ K := by
      by_contra jk
      exact jv (mem_union_right _ (mem_filter.mpr ⟨mem_sdiff.mpr ⟨jd,jk⟩,i,iu,ij⟩))
    exact ⟨i,iu,j,jk,fun h => jv (uv h),ij⟩
  obtain ⟨outside,w,wu,wi⟩ := mem_filter.mp out
  obtain ⟨id',ik⟩ := mem_sdiff.mp outside
  have eq : j = w := card_le_one.mp (small i id' ik) _
    (mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr ij,jd⟩) _
    (mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr wi.symm,sub (uk wu)⟩)
  exact (jv (eq.symm ▸ uv wu)).elim

variable {k : ℕ} {T : SimpleGraph (Fin (k+1))} [DecidableRel T.Adj]

/-- Delete all outside leaves, then the remaining degree-two vertices
that lost a leaf. No disjointness between different pairs is assumed. -/
theorem reach (ht : T.IsTree) {r : Fin (k+1)} {K : Finset (Fin (k+1))} (rk : r ∈ K)
    (outer : ∀ j ∉ K, 2 ≤ T.degree j → T.degree j = 2 ∧
      ∃ i ∈ K, T.Adj i j ∧ ∃ l ∉ K, l ≠ i ∧ T.Adj j l ∧ T.degree l ≤ 1) :
    ∀ U ⊆ K, r ∈ U → ¬ K ⊆ U → ∃ i ∈ U, ∃ j ∈ K, j ∉ U ∧ T.Adj i j := by
  let D := K ∪ (univ.filter fun j => 2 ≤ T.degree j)
  have kd : K ⊆ D := subset_union_left
  have full : ConnectedOn T D := by
    refine ⟨⟨r,kd rk⟩,?_⟩
    intro U _ un miss
    by_contra! no
    have closed (u) (hu : u ∈ U) (w) (hw : w ∉ U) (uw : T.Adj u w) : T.degree w ≤ 1 := by
      by_contra! big
      exact no u hu w (mem_union_right _ (mem_filter.mpr ⟨mem_univ _,big⟩)) hw uw
    have stop := GrowCut.stop ht un closed
    apply miss
    intro w wd
    by_contra wu
    obtain ⟨u,hu,wu'⟩ := stop w wu
    exact no u hu w wd wu wu'.symm
  intro U uk ru miss
  refine (peel kd ⟨r,rk⟩ full ?_).2 U uk ⟨r,ru⟩ miss
  intro j jd jk
  have big := (mem_filter.mp ((mem_union.mp jd).resolve_left jk)).2
  obtain ⟨two,_,_,_,l,lk,_,jl,leaf⟩ := outer j jk big
  have out : l ∉ D := by
    intro ld
    have := (mem_filter.mp ((mem_union.mp ld).resolve_left lk)).2
    omega
  have sub : T.neighborFinset j ∩ D ⊆ (T.neighborFinset j).erase l := by
    intro a ha
    obtain ⟨an,ad⟩ := mem_inter.mp ha
    exact mem_erase.mpr ⟨fun eq => out (eq ▸ ad),an⟩
  have left := card_erase_add_one ((T.mem_neighborFinset _ _).mpr jl)
  rw [card_neighborFinset_eq_degree,two] at left
  exact (card_le_card sub).trans (by omega)

end LKS.Pruned
