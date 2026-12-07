import SelectCore
open Finset Digraph Sumner.Eight Sumner.Eight.Helpers SumnerUniversalTournamentConjecture
open private degree_sum_finset from OMAReductions.R_SumnerUniversalTournamentConjecture_sumner_conjecture_R1_H3_R1_H3_R1_H2_R1
namespace Sumner.Repeated
variable {P L V : Type} [Fintype P] [DecidableEq P] [Fintype L] [DecidableEq L]
    [Fintype V] [DecidableEq V]
abbrev high (G : Digraph V) [DecidableRel G.Adj] (n : ℕ) (b : Bool) :=
  univ.filter fun v => n-1 ≤ (univ.filter ((signed G b).Adj v)).card

/-- Two double groups in each direction. The only additional input is the
oriented-path statement in the larger high-degree set. -/
theorem double_pairs_of_paths {C : Digraph P} [DecidableRel C.Adj] {G : Digraph V}
    [DecidableRel G.Adj] {n : ℕ} (tree : IsOrientedTree C) (key : L → P × Bool)
    (order : Fintype.card P+Fintype.card L=n) (host : Fintype.card V=2*n-2)
    (hk : 8≤Fintype.card L) (t : G.IsTournament) (hs : semi G (n-5))
    (pairs : ∀ b, ∃ i j : P, i≠j ∧ 2≤(fiber key (i,b)).card ∧ 2≤(fiber key (j,b)).card)
    (paths : ∀ b, n-1≤(high G n b).card → PathSupply G (high G n b)) :
    ∃ f : Copy C G, score C G key f=0 := by
  classical
  have full : high G n true ∪ high G n false = univ := by
    apply eq_univ_of_forall
    intro v
    have eq := degree_sum_finset t univ v (mem_univ _)
    rw [card_univ,host] at eq
    by_cases q : n-1≤(univ.filter (G.Adj v)).card
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _,q⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _,show n-1≤(univ.filter fun w => G.Adj w v).card by omega⟩)
  have total := card_union_le (high G n true) (high G n false)
  rw [full,card_univ,host] at total
  obtain ⟨b,big⟩ : ∃ b, n-1≤(high G n b).card := by
    by_cases yes : n-1≤(high G n true).card
    · exact ⟨true,yes⟩
    · exact ⟨false,by omega⟩
  obtain ⟨i,j,ne,wi,wj⟩ := pairs b
  obtain ⟨g,inj,hi,hj⟩ := twoPinsFromPaths G (high G n b) (paths b big) (n-5) hs
    (Fintype.card P) C rfl tree (by omega) (by omega) i j ne
  refine ⟨⟨g,inj⟩,(zero_iff_hall _).mpr ?_⟩
  intro S
  by_contra! bad
  have obs (p : P) (h : g p ∈ high G n b) :=
    (readObstruction G key (fun x => g x) inj order host (by omega) t hs (p,b)
      (mem_filter.mp h).2 S bad).1
  have oi := obs i hi; have oj := obs j hj
  have dis : Disjoint (fiber key (i,b)) (fiber key (j,b)) := disjoint_left.mpr fun l h k =>
    ne (congrArg Prod.fst ((mem_filter.mp h).2.symm.trans (mem_filter.mp k).2))
  have sub : fiber key (i,b) ∪ fiber key (j,b) ⊆ univ \ S := by
    intro l hl
    refine mem_sdiff.mpr ⟨mem_univ _,fun h => ?_⟩
    rcases mem_union.mp hl with u|v
    · exact oi.omitted ((mem_filter.mp u).2 ▸ mem_image_of_mem key h)
    · exact oj.omitted ((mem_filter.mp v).2 ▸ mem_image_of_mem key h)
  have c := card_le_card sub
  rw [card_union_of_disjoint dis,card_sdiff_of_subset (subset_univ S),card_univ] at c
  have d := oi.few
  omega
end Sumner.Repeated
