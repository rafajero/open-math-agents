import Early
open Finset SumnerUniversalTournamentConjecture
namespace SumnerLowDegree.Early
open Degrees HallCut Strip

variable {V I : Type} [Fintype V] [DecidableEq V] [Fintype I] [DecidableEq I]

omit [DecidableEq I] in
/-- Charge every retained extra site to a strictly earlier vertex. -/
theorem paid_before (r : V → ℤ) (C X : Finset V) (owner : V → V) (parent : I → V)
    (early : ∀ y ∈ X, r (owner y) < r y)
    (budget : ∀ u, (X.filter fun y => owner y = u).card ≤
      2*(univ.filter fun j => parent j = u).card)
    (x : V) (base : x ∈ C \ X) :
    (before r x ∩ C).card + 1 ≤ (C \ X).card +
      2*(univ.filter fun j => r (parent j) < r x).card := by
  classical
  let Y := before r x
  let A := Y ∩ X
  let B := univ.filter fun j => r (parent j) < r x
  have eqA := card_eq_sum_card_fiberwise (s := A) (t := Y) (f := owner) (by
    intro y hy
    obtain ⟨m,h⟩ := mem_inter.mp hy
    exact mem_filter.mpr ⟨mem_univ _,lt_trans (early y h) (mem_filter.mp m).2⟩)
  have eqB := card_eq_sum_card_fiberwise (s := B) (t := Y) (f := parent) (by
    intro j hj
    exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hj).2⟩)
  have paid : A.card ≤ 2*B.card := by
    rw [eqA,eqB,Finset.mul_sum]
    apply Finset.sum_le_sum
    intro u hu
    have sub : A ⊆ X := inter_subset_right
    have le := card_le_card (filter_subset_filter (fun y => owner y = u) sub)
    have sub' : (univ.filter fun j => parent j = u) ⊆ B.filter (fun j => parent j = u) := by
      intro j hj
      obtain ⟨m,h⟩ := mem_filter.mp hj
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨m,by rw [h]; exact (mem_filter.mp hu).2⟩,h⟩
    exact le.trans ((budget u).trans (Nat.mul_le_mul_left 2 (card_le_card sub')))
  have cover : Y ∩ C ⊆ (C \ X).erase x ∪ A := by
    intro y hy
    obtain ⟨m,k⟩ := mem_inter.mp hy
    by_cases h : y ∈ X
    · exact mem_union_right _ (mem_inter.mpr ⟨m,h⟩)
    have ne : y ≠ x := fun e => lt_irrefl _ (show r x < r x by simpa only [e] using (mem_filter.mp m).2)
    exact mem_union_left _ (mem_erase.mpr ⟨ne,mem_sdiff.mpr ⟨k,h⟩⟩)
  have cnt := (card_le_card cover).trans (card_union_le _ _)
  rw [card_erase_of_mem base] at cnt
  have pos := card_pos.mpr (show (C \ X).Nonempty from ⟨x,base⟩)
  change (Y ∩ C).card+1 ≤ (C \ X).card+2*B.card
  omega

variable {W : Type} [Fintype W] [DecidableEq W]
  {D : Digraph W} {G : Digraph V} [DecidableRel G.Adj] {L : Finset W}

theorem extend_grouped (plan : LeafPlan D L) (source : ∀ l, plan.sink l = false)
    (f : Digraph.Hom (⟨fun a b : ↥(Lᶜ) => D.Adj a.val b.val⟩ : Digraph ↥(Lᶜ)) G)
    (hf : Function.Injective f) {r : V → ℤ} (bal : Balanced G r)
    (X : Finset V) (owner : V → V)
    (real : ∀ l, f (plan.parent l) ∉ X)
    (early : ∀ y ∈ X, r (owner y) < r y)
    (budget : ∀ u, (X.filter fun y => owner y = u).card ≤
      2*(univ.filter fun j => f (plan.parent j) = u).card)
    (room : ∀ l, 2*L.card+(coreImage (fun a => f a) \ X).card ≤
      (before r (f (plan.parent l)) \ coreImage (fun a => f a)).card+1) :
    Embeds D G := by
  apply extend_sources plan source f hf bal _ room
  intro l
  exact paid_before r _ X owner (fun j => f (plan.parent j)) early budget _
    (mem_sdiff.mpr ⟨mem_image.mpr ⟨plan.parent l,mem_univ _,rfl⟩,real l⟩)

#print axioms paid_before
#print axioms extend_grouped
end SumnerLowDegree.Early
