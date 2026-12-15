import BOJoin
import BOEarly
import BOECrop
namespace BurrP1.Twin.Spine.Multi
open Finset SimpleGraph Thirteen
open OMA.S_opg_oriented_trees_in_n_chromatic_digraphs
open scoped Classical
variable {V : Type} [Fintype V] {c t b d m k : ℕ}

def Budget (c t d b : ℕ) := (c+2*(t+d+b)-3)/2

/-- Early requests count twice for every vertex at or after their position.
Direct leaves may lie much farther along the spine than active parents. -/
theorem within (a : Fin t → Fin c) (u : Fin d → Fin c) (hc : 0<c) (ht : 0<t) (tb : t≤b)
    (pos : ∀ z,(a z).val ≤ allowance t)
    (later : ∀ z,(u z).val < 2*(t+b)) : Band (Budget c t d b) a u := by
  intro z
  let i := (Sum.elim a u z).val
  let S := univ.filter (fun w => i ≤ (Sum.elim a u w).val)
  change c+i+2*S.card ≤ _
  unfold Budget
  by_cases lo : i<2*b
  · have : S.card ≤ t+d := by simpa [Branch] using card_le_univ S
    omega
  have hi (w : Fin t) : (a w).val < i := by
    have := pos w
    unfold allowance at this
    omega
  have sub : S ⊆ univ.image (Sum.inr : Fin d → Branch t d) := by
    rintro (w|w) hw
    · exact (not_le.mpr (hi w) (mem_filter.mp hw).2).elim
    exact mem_image_of_mem _ (mem_univ w)
  have num : S.card ≤ d := (card_le_card sub).trans (card_image_le.trans (by simp))
  have h : i < 2*(t+b) := by
    unfold i
    rcases z with w|w
    · simpa using (show (a w).val < 2*(t+b) by have := pos w;unfold allowance at this;omega)
    exact later w
  omega

def Window (b : ℕ) (a : Fin t → Fin c) (u : Fin d → Fin c) :=
  (Gates a ∨ Shifted a u) ∧ Band (Budget c t d b) a u

theorem distinctWindow (a : Fin t → Fin c) (u : Fin d → Fin c)
    (hc : 0<c) (ht : 0<t) (tb : t≤b) (ai : Function.Injective a)
    (pos : ∀ z,1≤(a z).val ∧ (a z).val≤allowance t)
    (dir : ∀ z,1≤(u z).val ∧ (u z).val<2*(t+b)) : Window b a u :=
  ⟨.inr (shiftedDistinct a u ai pos (fun z => (dir z).1)),
    within a u hc ht tb (fun z => (pos z).2) (fun z => (dir z).2)⟩

#print axioms within
#print axioms distinctWindow
end BurrP1.Twin.Spine.Multi
