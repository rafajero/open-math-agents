import Cut18
open Finset Digraph Sumner.Round57 Sumner.Eight.Helpers
namespace Sumner.Round61
variable {V : Type} [Fintype V] [DecidableEq V] (G : Digraph V) [DecidableRel G.Adj]
omit [DecidableRel G.Adj] in
theorem survivingNeighbors (size : 3≤Fintype.card V) (conn : H2Connected G)
    (v : V) (S : Finset V) (small : S.card≤1) (free : v∉S) :
    (∃ x, x∉S ∧ x≠v ∧ G.Adj v x) ∧ (∃ x, x∉S ∧ x≠v ∧ G.Adj x v) := by
  classical
  let A := (insert v S)ᶜ
  have prop : insert v S ≠ univ := by
    intro eq
    have h := congrArg Finset.card eq
    rw [card_insert_of_notMem free,card_univ] at h
    omega
  have non : A.Nonempty := by
    by_contra! empty
    apply prop
    apply eq_univ_of_forall
    intro x
    by_contra hx
    have ax : x∈A := mem_compl.mpr hx
    rw [empty] at ax
    exact notMem_empty x ax
  constructor
  · obtain ⟨x,hx,y,hy,hn,e⟩ := conn S small A
      (disjoint_left.mpr fun z hz h => (mem_compl.mp h) (mem_insert_of_mem hz)) non (by
        intro eq
        have h : v∈S∪A := eq ▸ mem_univ v
        rcases mem_union.mp h with h|h
        · exact free h
        · exact (mem_compl.mp h) (mem_insert_self _ _))
    have hit : y=v := by
      by_contra ne
      exact hn (mem_compl.mpr (fun h => (mem_insert.mp h).elim ne hy))
    subst y
    exact ⟨x,fun h => (mem_compl.mp hx) (mem_insert_of_mem h),fun h => (mem_compl.mp hx) (mem_insert.mpr (Or.inl h)),e⟩
  · obtain ⟨x,hx,y,hs,hy,e⟩ := conn S small {v} (by simpa using free) (by simp) (by simpa using prop)
    have h := mem_singleton.mp hx
    subst x
    exact ⟨y,hs,by simpa using hy,e⟩
theorem semiTwoOfH2 (size : 3≤Fintype.card V) (conn : H2Connected G) : semi G 2 := by
  intro v
  constructor
  · by_contra! h
    let N := univ.filter (G.Adj v)
    have le : (N.erase v).card ≤ 1 := (card_le_card (erase_subset _ _)).trans (by dsimp [N]; omega)
    obtain ⟨x,hx,ne,e⟩ := (survivingNeighbors G size conn v (N.erase v) le (notMem_erase _ _)).1
    exact hx (mem_erase.mpr ⟨ne,mem_filter.mpr ⟨mem_univ _,e⟩⟩)
  · by_contra! h
    let N := univ.filter (fun u => G.Adj u v)
    have le : (N.erase v).card ≤ 1 := (card_le_card (erase_subset _ _)).trans (by dsimp [N]; omega)
    obtain ⟨x,hx,ne,e⟩ := (survivingNeighbors G size conn v (N.erase v) le (notMem_erase _ _)).2
    exact hx (mem_erase.mpr ⟨ne,mem_filter.mpr ⟨mem_univ _,e⟩⟩)
end Sumner.Round61
