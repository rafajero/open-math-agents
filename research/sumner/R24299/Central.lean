import Join
import Order
open Finset SumnerUniversalTournamentConjecture
open OMA.R_SumnerUniversalTournamentConjecture_sumner_conjecture_R4
  (embeds_induced_forest_of_ih)
namespace SumnerLowDegree.Strip
open Degrees HallCut
variable {V W : Type} [DecidableEq V] [Fintype V] [DecidableEq W] [Fintype W]
  {D : Digraph W} {G : Digraph V} [DecidableRel G.Adj] {L : Finset W} {n : ℕ}

omit [Fintype V] in
theorem trim (r : V → ℤ) (inj : Function.Injective r) (S : Finset V) (k : ℕ)
    (fit : k ≤ S.card) :
    ∃ U ⊆ S, U.card + k = S.card ∧ ∀ x ∈ U, ∀ y ∈ S \ U, r y < r x := by
  induction k generalizing S with
  | zero => exact ⟨S,Subset.rfl,by simp,by simp⟩
  | succ k ih =>
    obtain ⟨a,ha,low⟩ := exists_min_image S r (card_pos.mp (by omega))
    have size := card_erase_of_mem ha
    obtain ⟨U,sub,card,less⟩ := ih (S.erase a) (by omega)
    refine ⟨U,sub.trans (erase_subset _ _),by omega,?_⟩
    intro x hx y hy
    obtain ⟨m,z⟩ := mem_sdiff.mp hy
    by_cases e : y = a
    · subst y
      obtain ⟨ne,h⟩ := mem_erase.mp (sub hx)
      exact lt_of_le_of_ne (low _ h) (fun t => ne (inj t.symm))
    exact less x hx y (mem_sdiff.mpr ⟨mem_erase.mpr ⟨e,m⟩,z⟩)

theorem middle (r : V → ℤ) (inj : Function.Injective r) (P Q m : ℕ)
    (size : Fintype.card V = 2*P + 2*Q + m) :
    ∃ U : Finset V, U.card = m ∧ ∀ C ⊆ U, Central r C P Q := by
  obtain ⟨S,_,sz,lo⟩ := trim r inj univ (2*P) (by rw [card_univ]; omega)
  rw [card_univ] at sz
  obtain ⟨U,sub,card,hi⟩ := trim (fun x => -r x)
    (by intro x y e; exact inj (neg_inj.mp e)) S (2*Q) (by omega)
  refine ⟨U,by omega,?_⟩
  intro C cu x hx
  have h := cu hx
  constructor
  · have b := card_le_card (show univ \ S ⊆ before r x \ C from by
      intro y hy
      exact mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ _,lo x (sub h) y hy⟩,
        fun k => (mem_sdiff.mp hy).2 (sub (cu k))⟩)
    rw [card_sdiff_of_subset (subset_univ S),card_univ] at b
    omega
  · have b := card_le_card (show S \ U ⊆ after r x \ C from by
      intro y hy
      exact mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ _,neg_lt_neg_iff.mp (hi x h y hy)⟩,
        fun k => (mem_sdiff.mp hy).2 (cu k)⟩)
    rw [card_sdiff_of_subset sub] at b
    omega

/-- Mixed leaves with at most one missing parent of each sign. No low
degree hypothesis, heart exclusion or bound on the number of leaves. -/
theorem mixed_dense (ih : Induction.SmallerSumner n) (pat : Fintype.card W = n)
    (tree : IsOrientedTree D) (host : Fintype.card V = 2*n-2) (tour : G.IsTournament)
    (plan : LeafPlan D L) (core : 3 ≤ (Lᶜ).card)
    (many : ∀ dir, (Lᶜ).card - 1 ≤ ((plan.leavesOf dir).image plan.parent).card) :
    Embeds D G := by
  let P := (plan.leavesOf false).card
  let Q := (plan.leavesOf true).card
  have eq : P + Q = L.card := by
    have e : plan.leavesOf false ∪ plan.leavesOf true = univ := by
      ext l
      simp [LeafPlan.leavesOf]
    have d : Disjoint (plan.leavesOf false) (plan.leavesOf true) := by
      apply disjoint_left.mpr
      intro l a b
      have := (mem_filter.mp a).2
      have := (mem_filter.mp b).2
      grind
    unfold P Q
    rw [← card_union_of_disjoint d,e,card_univ,Fintype.card_coe]
  have p : (Lᶜ).card - 1 ≤ P := (many false).trans card_image_le
  have count : (Lᶜ).card = n - L.card := by rw [card_compl,pat]
  obtain ⟨r,bal⟩ := exists_balanced tour
  obtain ⟨U,size,centr⟩ := middle r bal.inj P Q (2*(Lᶜ).card-2) (by omega)
  obtain ⟨g,gi⟩ := embeds_induced_forest_of_ih ih tree (A := Lᶜ) (by omega) (by omega)
    tour (U := U) (by omega) (by omega)
  let f : Digraph.Hom (⟨fun a b : ↥(Lᶜ) => D.Adj a.val b.val⟩ : Digraph ↥(Lᶜ)) G :=
    ⟨fun a => (g a).val,fun h => g.map_adj' h⟩
  apply embeds_of_balanced_central_core tour plan f (fun _ _ e => gi (Subtype.ext e))
    (by omega) core many bal
  apply centr
  intro x h
  obtain ⟨a,_,rfl⟩ := mem_image.mp h
  exact (g a).property

#print axioms trim
#print axioms middle
#print axioms mixed_dense
end SumnerLowDegree.Strip
