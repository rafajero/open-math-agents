import Balance
import Strip
open Finset SumnerUniversalTournamentConjecture
namespace SumnerLowDegree.Early
open Degrees HallCut Strip
variable {V W : Type} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
  {D : Digraph W} {G : Digraph V} [DecidableRel G.Adj] {L : Finset W}

/-- Earliest parent in a Hall demand. Earlier omitted leaves pay for
twice as many extra positions used by the retained tree. -/
theorem extend_sources (plan : LeafPlan D L) (source : ∀ l, plan.sink l = false)
    (f : Digraph.Hom (⟨fun a b : ↥(Lᶜ) => D.Adj a.val b.val⟩ : Digraph ↥(Lᶜ)) G)
    (hf : Function.Injective f) {r : V → ℤ} (bal : Balanced G r)
    (c : ℕ)
    (room : ∀ l, 2*L.card+c ≤ (before r (f (plan.parent l)) \ coreImage (fun a => f a)).card+1)
    (pay : ∀ l, (before r (f (plan.parent l)) ∩ coreImage (fun a => f a)).card + 1 ≤
      c + 2*(univ.filter fun j => r (f (plan.parent j)) < r (f (plan.parent l))).card) :
    Embeds D G := by
  let C := coreImage (fun a => f a)
  let opt := plan.available G (fun a => f a)
  suffices h : ∀ S : Finset L, S.card ≤ (S.biUnion opt).card by
    obtain ⟨g,gi,hg⟩ := (all_card_le_biUnion_card_iff_existsInjective' opt).mp h
    exact extends_core_matching plan f hf g gi hg
  intro S
  by_cases s : S.Nonempty
  swap
  · simp [not_nonempty_iff_eq_empty.mp s]
  obtain ⟨l,hl,lo⟩ := exists_min_image S (fun j => r (f (plan.parent j))) s
  let x := f (plan.parent l)
  let Y := before r x
  have earlier := card_le_card (show (univ.filter fun j => r (f (plan.parent j)) < r x) ⊆ Sᶜ from
    fun j hj => mem_compl.mpr fun h => (not_lt.mpr (lo j h)) (mem_filter.mp hj).2)
  rw [card_compl,Fintype.card_coe] at earlier
  have load : (Y ∩ C).card+1 ≤ c+2*(L.card-S.card) :=
    (pay l).trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ earlier) _)
  have wins : inc G.Adj Y x ⊆ S.biUnion opt ∪ (Y ∩ C) := by
    intro y hy
    obtain ⟨m,k⟩ := mem_filter.mp hy
    by_cases e : y ∈ C
    · exact mem_union_right _ (mem_inter.mpr ⟨m,e⟩)
    apply mem_union_left
    apply mem_biUnion.mpr
    refine ⟨l,hl,?_⟩
    simpa only [opt, LeafPlan.available,slots,label,source, Bool.false_eq_true,if_false] using
      (show y ∈ inc G.Adj Cᶜ x from mem_filter.mpr ⟨mem_compl.mpr e,k⟩)
  have a := (card_le_card wins).trans (card_union_le _ _)
  have b : Y.card ≤ 2*(inc G.Adj Y x).card := bal.left x
  have p : 2*L.card+c ≤ (Y \ C).card+1 := room l
  have q := card_sdiff_add_card_inter Y C
  have sm : S.card ≤ L.card := by simpa using card_le_univ S
  omega

#print axioms extend_sources
end SumnerLowDegree.Early
