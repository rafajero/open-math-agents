import Flexible
open Finset SumnerUniversalTournamentConjecture
namespace SumnerLowDegree.Early
open Degrees HallCut Strip
variable {V W : Type} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
  {D : Digraph W} {G : Digraph V} [DecidableRel G.Adj] {L : Finset W}

omit [Fintype V] in
/-- A leaf is charged only when its owner AND every required sibling
are strictly before the current anchor. -/
theorem released_bound {Y C X : Finset V} (owner : V → V) (req : V → Finset V)
    (load : V → ℕ)
    (order : ∀ y ∈ Y ∩ X, owner y ∈ Y ∧ req (owner y) ⊆ Y)
    (capacity : ∀ u, (X.filter fun y => owner y = u).card ≤ load u) :
    (Y ∩ C).card ≤ (Y ∩ (C \ X)).card +
      ∑ u ∈ Y.filter (fun u => req u ⊆ Y), load u := by
  let A := Y ∩ X
  let B := Y.filter (fun u => req u ⊆ Y)
  have fiber := card_eq_sum_card_fiberwise (s := A) (t := B) (f := owner)
    (fun y hy => mem_filter.mpr (order y hy))
  have h : A.card ≤ ∑ u ∈ B, load u := by
    rw [fiber]
    exact sum_le_sum (fun u _ =>
      (card_le_card (filter_subset_filter (fun y => owner y = u) inter_subset_right)).trans
        (capacity u))
  have cover : Y ∩ C ⊆ (Y ∩ (C \ X)) ∪ A := by
    intro y hy
    obtain ⟨a,b⟩ := mem_inter.mp hy
    by_cases m : y ∈ X
    · exact mem_union_right _ (mem_inter.mpr ⟨a,m⟩)
    exact mem_union_left _ (mem_inter.mpr ⟨a,mem_sdiff.mpr ⟨b,m⟩⟩)
  exact (card_le_card cover).trans ((card_union_le _ _).trans (Nat.add_le_add_left h _))

theorem extend_after_children (plan : LeafPlan D L) (source : ∀ l, plan.sink l = false)
    (f : Digraph.Hom (⟨fun a b : ↥(Lᶜ) => D.Adj a.val b.val⟩ : Digraph ↥(Lᶜ)) G)
    (hf : Function.Injective f) {r : V → ℤ} (bal : Balanced G r)
    (X : Finset V) (owner : V → V) (req : V → Finset V) (load : V → ℕ)
    (order : ∀ y ∈ X, r (owner y) < r y ∧ ∀ z ∈ req (owner y), r z < r y)
    (capacity : ∀ u, (X.filter fun y => owner y = u).card ≤ load u)
    (paid : ∀ l, let x := f (plan.parent l)
      let Y := before r x
      let C := coreImage (fun a => f a)
      (Y ∩ (C \ X)).card + (∑ u ∈ Y.filter (fun u => req u ⊆ Y), load u) +
        2 * L.card ≤ (Y \ C).card +
          2 * (univ.filter fun j => r (f (plan.parent j)) < r x).card + 1) :
    Embeds D G := by
  apply extend_sources_with_slack plan source f hf bal
  intro l
  apply le_trans _ (paid l)
  apply Nat.add_le_add_right
  apply released_bound owner req load _ capacity
  intro y hy
  obtain ⟨a,b⟩ := mem_inter.mp hy
  obtain ⟨p,q⟩ := order y b
  exact ⟨mem_filter.mpr ⟨mem_univ _, lt_trans p (mem_filter.mp a).2⟩,
    fun z hz => mem_filter.mpr ⟨mem_univ _, lt_trans (q z hz) (mem_filter.mp a).2⟩⟩

#print axioms released_bound
#print axioms extend_after_children
end SumnerLowDegree.Early

namespace SumnerLowDegree.Early
variable {V : Type} [Fintype V] [DecidableEq V]

/-- Local transfers from a parent and its required children imply the
prefix inequality simultaneously for every prefix. -/
theorem transfer_bound (Y : Finset V) (req : V → Finset V)
    (load supply : V → ℕ) (pay : V → V → ℕ)
    (support : ∀ u v, pay u v ≠ 0 → v = u ∨ v ∈ req u)
    (rows : ∀ u, load u ≤ ∑ v, pay u v)
    (cols : ∀ v, ∑ u, pay u v ≤ 2 * supply v) :
    (∑ u ∈ Y.filter (fun u => req u ⊆ Y), load u) ≤ 2 * ∑ v ∈ Y, supply v := by
  let A := Y.filter (fun u => req u ⊆ Y)
  calc
    _ ≤ ∑ u ∈ A, ∑ v ∈ Y, pay u v := by
      apply sum_le_sum
      intro u hu
      apply (rows u).trans
      apply le_of_eq
      symm
      apply sum_subset (subset_univ _)
      intro v _ hv
      by_contra nz
      obtain ⟨mem,sub⟩ := mem_filter.mp hu
      rcases support u v nz with h|h
      · exact hv (h.symm ▸ mem)
      · exact hv (sub h)
    _ = ∑ v ∈ Y, ∑ u ∈ A, pay u v := sum_comm
    _ ≤ ∑ v ∈ Y, 2 * supply v := by
      apply sum_le_sum
      intro v _
      exact (sum_le_sum_of_subset (subset_univ A)).trans (cols v)
    _ = _ := by rw [Finset.mul_sum]
#print axioms transfer_bound
end SumnerLowDegree.Early
