import Sumner_Heart105
import Sumner_Terminal103

namespace SumnerLocal.Round105
open Finset SumnerLocal.Round104 SumnerLocal.Round103
variable {V U : Type*} [Fintype V] [DecidableEq V] [DecidableEq U]

/-- Use the proved structural alternative at the R103 cut. The correspondence
from directed trees to the certified finite forest model is supplied separately. -/
theorem cut_of_block_or_heart (D : V → V → Prop) [DecidableRel D]
    (G : U → U → Prop) (P Q : Finset U) (nh : ¬ FourHeart D)
    (alt : (∃ B : Finset V, B.card=7 ∧ Terminal D univ B ∧ Fits D G B P) ∨ FourHeart D)
    (size : 9 ≤ Fintype.card V) (room : 2*(Fintype.card V-7)-2 ≤ Q.card)
    (ih : ∀ A : Finset V, 2 ≤ A.card → A.card < Fintype.card V →
      2*A.card-2 ≤ Q.card → Fits D G A Q)
    (sep : Disjoint P Q) (cross : ∀ q ∈ Q, ∀ p ∈ P, G q p) :
    ∃ f : V → U, Function.Injective f ∧ ∀ x y, D x y → G (f x) (f y) := by
  obtain ⟨B,h7,ht,fit⟩ := alt.resolve_right nh
  exact seven D G B P Q _ rfl size h7 room ih sep cross
    (fun x hx y => ht x hx y (mem_univ _)) fit

set_option linter.hashCommand false
#print axioms cut_of_block_or_heart
end SumnerLocal.Round105
