import HallCutLeaves

open Finset SumnerUniversalTournamentConjecture
open OMA.R_SumnerUniversalTournamentConjecture_sumner_conjecture_R4
  (embeds_induced_forest_of_ih)

namespace SumnerLowDegree.HallCut
open Degrees

variable {V W : Type} [Fintype V] [Fintype W] [DecidableEq W] [DecidableEq V]
  {D : Digraph W} {G : Digraph V} [DecidableRel G.Adj] {L : Finset W} {n : ℕ}

/-- A family of parents satisfies Hall if the reservoir neighbors of one of
its members alone cover the family's total demand. -/
theorem embeds_of_reservoir_parent_witness
    (plan : LeafPlan D L) (sink : ∀ l, plan.sink l = true) (Z : Finset V)
    (f : Digraph.Hom (⟨fun a b : ↥(Lᶜ) => D.Adj a.val b.val⟩ : Digraph ↥(Lᶜ)) G)
    (hf : Function.Injective f) (outside : ∀ a, f a ∈ Zᶜ)
    (witness : ∀ P : Finset ↥(Lᶜ), P ⊆ univ.image plan.parent → P.Nonempty →
      ∃ a ∈ P, (demands plan.parent P).card ≤ (out G.Adj Z (f a)).card) :
    Embeds D G := by
  let options := fun a => out G.Adj Z (f a)
  by_contra bad
  obtain ⟨P, active, deficit, _, _⟩ := exists_minimal_weighted_deficiency plan.parent options (by
    rintro ⟨g, injective, allowed⟩
    apply bad (extends_core_matching plan f hf g injective _)
    intro l
    have allowedZ := mem_filter.mp (allowed l)
    have free : g l ∉ coreImage (fun a => f a) := by
      intro used
      obtain ⟨a, _, eq⟩ := mem_image.mp used
      exact mem_compl.mp (eq ▸ outside a) allowedZ.1
    simpa only [slots, label, sink, if_true, out] using
      (mem_filter.mpr ⟨mem_compl.mpr free, allowedZ.2⟩ :
        g l ∈ out G.Adj (coreImage (fun a => f a))ᶜ (f (plan.parent l))))
  have nonempty : P.Nonempty := by
    by_contra! empty
    subst P
    simp [demands] at deficit
  obtain ⟨a, ha, enough⟩ := witness P active nonempty
  have inUnion := card_le_card (subset_biUnion_of_mem options ha)
  exact (not_le_of_gt deficit) (enough.trans inUnion)

/-- Reserve twice as many vertices as deleted sink leaves. For each feasible
number of parents, the degree threshold must bound their total demand, and
fewer than that many exterior vertices may fall below the threshold.
The latter condition expresses the bound on the ordered exterior degrees. -/
theorem embeds_of_ordered_reservoir
    (ih : Induction.SmallerSumner n)
    (pat : Fintype.card W = n) (tree : IsOrientedTree D)
    (host : Fintype.card V = 2*n-2) (tour : G.IsTournament)
    (plan : LeafPlan D L) (sink : ∀ l, plan.sink l = true)
    (leafPos : L.Nonempty) (coreSize : 2 ≤ n - L.card)
    (Z : Finset V) (reserveSize : Z.card = 2 * L.card) (threshold : ℕ → ℕ)
    (demandBound : ∀ P : Finset ↥(Lᶜ), P ⊆ univ.image plan.parent →
      (demands plan.parent P).card ≤ threshold P.card)
    (fewBelow : ∀ p, 0 < p → p ≤ (univ.image plan.parent).card →
      (Zᶜ.filter (fun x => (out G.Adj Z x).card < threshold p)).card < p) :
    Embeds D G := by
  have leafCard := card_pos.mpr leafPos
  have retained : (Lᶜ).card = n - L.card := by rw [card_compl, pat]
  have exterior : (Zᶜ).card = 2 * (n - L.card) - 2 := by
    rw [card_compl, host, reserveSize]
    omega
  obtain ⟨g, gi⟩ := embeds_induced_forest_of_ih ih tree (A := Lᶜ)
    (by omega) (by omega) tour (U := Zᶜ) (by omega) (by omega)
  let f : Digraph.Hom (⟨fun a b : ↥(Lᶜ) => D.Adj a.val b.val⟩ : Digraph ↥(Lᶜ)) G :=
    ⟨fun a => (g a).val, fun arc => g.map_adj' arc⟩
  have hf : Function.Injective f := fun _ _ eq => gi (Subtype.ext eq)
  apply embeds_of_reservoir_parent_witness plan sink Z f hf (fun a => (g a).property)
  intro P active nonempty
  have someParent : ∃ a ∈ P, threshold P.card ≤ (out G.Adj Z (f a)).card := by
    by_contra! allBelow
    have sub : P.image (fun a => f a) ⊆ Zᶜ.filter
        (fun x => (out G.Adj Z x).card < threshold P.card) := by
      intro x hx
      obtain ⟨a, ha, rfl⟩ := mem_image.mp hx
      exact mem_filter.mpr ⟨(g a).property, allBelow a ha⟩
    have count := card_le_card sub
    rw [card_image_of_injective _ hf] at count
    exact (not_le_of_gt (fewBelow P.card (card_pos.mpr nonempty) (card_le_card active))) count
  obtain ⟨a, ha, enough⟩ := someParent
  exact ⟨a, ha, (demandBound P active).trans enough⟩

#print axioms embeds_of_reservoir_parent_witness
#print axioms embeds_of_ordered_reservoir

end SumnerLowDegree.HallCut
