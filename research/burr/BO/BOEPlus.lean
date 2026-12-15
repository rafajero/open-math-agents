import BOELate
namespace BurrP1.Twin.Spine.Multi
open Finset SimpleGraph Thirteen
open scoped Classical
variable {V : Type} [Fintype V] [DecidableEq V] (A : V → V → Prop)
  [DecidableRel A] (ori : ∀ u v, A u v → ¬ A v u) {c t b m : ℕ}

include ori in
theorem latePlus (Z F : Finset V) (a : Fin t → Fin c) (hc : 0<c) (ht : 0<t)
    (ai : Function.Injective a) (pos : ∀ z,(a z).val < allowance t+3)
    (sz : m+2=c+t+b+1)
    (thin : ∀ x ∉ F, (out A univ x \ F).card ≤ b+c-1 ∧
      (out A univ x).card ≤ b+c-1+(t-1)/2)
    (high : ∀ x ∈ Z \ F, m < (inc A univ x).card)
    (bad : ¬ Density.colours A Z (2*m+1))
    {n : ℕ} (pal : Density.colours A F n) (short : c-1+n≤2*m+1)     : Ready A F b a hc ∨
    ∃ U ⊆ Z \ F, U.Nonempty ∧
      (∀ x ∈ U, b+c-1 ≤ (inc A U x).card ∧ b+c-1 ≤ (out A U x).card) ∧
      ∀ x ∈ U, m < (inc A univ x).card := by
  rcases rankBudget A ori Z F hc (j:=allowance t+3) thin bad pal short
    with yes|⟨U,sub,ne,deg⟩
  · exact .inl (prepare A ori Z F a hc ai pos sz high yes)
  right
  refine ⟨U,sub,ne,balance A U _ ?_,fun x hx => high x (sub hx)⟩
  intro y hy
  obtain ⟨e,v⟩ := deg y hy
  unfold allowance at e
  exact ⟨by omega,v⟩

#print axioms latePlus
end BurrP1.Twin.Spine.Multi
