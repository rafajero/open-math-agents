import Sumner_TwoLeafPools

namespace SumnerLocal.Round103
open Finset

/-- An injective map on S, sending its vertices into U and preserving all its arcs. -/
def Fits {W V : Type*} (D : W → W → Prop) (G : V → V → Prop)
    (S : Finset W) (U : Finset V) : Prop :=
  ∃ f : S → U, Function.Injective f ∧ ∀ x y, D x.val y.val → G (f x).val (f y).val

/-- A terminal block with a specified embedding needs no degree condition inside P. -/
theorem glue {W V : Type*} [Fintype W] [DecidableEq W]
    (D : W → W → Prop) (G : V → V → Prop) (B : Finset W) (P Q : Finset V)
    (sep : Disjoint P Q) (cross : ∀ q ∈ Q, ∀ p ∈ P, G q p)
    (closed : ∀ x ∈ B, ∀ y, D x y → y ∈ B)
    (inside : Fits D G B P) (outside : Fits D G Bᶜ Q) :
    ∃ f : W → V, Function.Injective f ∧ ∀ x y, D x y → G (f x) (f y) := by
  classical
  obtain ⟨a, ha, ea⟩ := inside
  obtain ⟨b, hb, eb⟩ := outside
  let f (x : W) := if h : x ∈ B then (a ⟨x,h⟩).val else (b ⟨x, mem_compl.mpr h⟩).val
  refine ⟨f, ?_, ?_⟩
  · intro x y h
    by_cases hx : x ∈ B <;> by_cases hy : y ∈ B <;> simp only [f,dif_pos,dif_neg,hx,hy] at h
    · exact congrArg Subtype.val (ha (Subtype.ext h))
    · exact False.elim (Finset.disjoint_left.mp sep (a ⟨x,hx⟩).2 (h.symm ▸ (b ⟨y,mem_compl.mpr hy⟩).2))
    · exact False.elim (Finset.disjoint_left.mp sep (a ⟨y,hy⟩).2 (h ▸ (b ⟨x,mem_compl.mpr hx⟩).2))
    · exact congrArg Subtype.val (hb (Subtype.ext h))
  · intro x y h
    by_cases hx : x ∈ B <;> by_cases hy : y ∈ B <;> simp only [f,dif_pos,dif_neg,hx,hy]
    · exact ea _ _ h
    · exact False.elim (hy (closed _ hx _ h))
    · exact cross _ (b ⟨x,mem_compl.mpr hx⟩).2 _ (a ⟨y,hy⟩).2
    · exact eb _ _ h

/-- The restricted forest induction premise is supplied in the public R4 by
embeds_induced_forest_of_ih. Only its specialization to target Q is needed. -/
theorem seven {W V : Type*} [Fintype W] [DecidableEq W]
    (D : W → W → Prop) (G : V → V → Prop) (B : Finset W) (P Q : Finset V)
    (n : ℕ) (order : Fintype.card W = n) (large : 9 ≤ n) (size : B.card = 7)
    (room : 2*(n-7)-2 ≤ Q.card)
    (forestIH : ∀ S : Finset W, 2 ≤ S.card → S.card < n →
      2*S.card-2 ≤ Q.card → Fits D G S Q)
    (sep : Disjoint P Q) (cross : ∀ q ∈ Q, ∀ p ∈ P, G q p)
    (closed : ∀ x ∈ B, ∀ y, D x y → y ∈ B) (inside : Fits D G B P) :
    ∃ f : W → V, Function.Injective f ∧ ∀ x y, D x y → G (f x) (f y) := by
  have hc : Bᶜ.card = n-7 := by rw [Finset.card_compl,order,size]
  apply glue D G B P Q sep cross closed inside
  apply forestIH <;> omega

/-- Reversing both relations transports the full embedding. -/
theorem dual {W V : Type*} {D : W → W → Prop} {G : V → V → Prop}
    (h : ∃ f : W → V, Function.Injective f ∧ ∀ x y, D y x → G (f y) (f x)) :
    ∃ f : W → V, Function.Injective f ∧ ∀ x y, D x y → G (f x) (f y) := by
  obtain ⟨f,hi,he⟩ := h
  exact ⟨f,hi,fun x y => he y x⟩

set_option linter.hashCommand false
#print axioms glue
#print axioms seven
#print axioms dual
end SumnerLocal.Round103
