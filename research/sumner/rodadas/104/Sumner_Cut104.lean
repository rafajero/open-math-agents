import Sumner_Pruning104
import Sumner_Terminal103

namespace SumnerLocal.Round104
open Finset
open SumnerLocal.Round103 (Fits)
variable {V U : Type*} [DecidableEq V]

/-- Only the finite 8..13 forest test is left on the right-hand side.
Closure is relative to the original tree on S. -/
theorem terminal_seven_of_bounded (R : V → V → Prop) (S : Finset V)
    (asym : ∀ x y, R x y → ¬ R y x)
    (acyc : ∀ A ⊆ S, A.Nonempty → ∃ x ∈ A, Source R A x)
    (cap : ∀ A ⊆ S, ∀ x ∈ A, (outs R A x).card ≤ 3)
    (size : 8 ≤ S.card) (hi : 5 ≤ (inners R S).card) (sk : (sinks R S).card ≤ 3)
    (G : U → U → Prop) (P : Finset U)
    (bounded : ∀ A ⊆ S, 8 ≤ A.card → A.card ≤ 13 → 5 ≤ (inners R A).card →
       (sinks R A).card ≤ 3 → ∃ B ⊆ A, B.card = 7 ∧ Terminal R A B ∧ Fits R G B P) :
    ∃ B ⊆ S, B.card = 7 ∧ Terminal R S B ∧ Fits R G B P := by
  obtain ⟨A,hA,ta,h8,h13,h5,h3⟩ := small_kernel R S asym acyc cap size hi sk
  obtain ⟨B,hB,h7,tb,fit⟩ := bounded A hA h8 h13 h5 h3
  exact ⟨B,hB.trans hA,h7,fun x hx y hy h => tb x hx y (ta x (hB hx) y hy h) h,fit⟩

theorem cut_of_bounded [Fintype V] (R : V → V → Prop)
    (asym : ∀ x y, R x y → ¬ R y x)
    (acyc : ∀ A : Finset V, A.Nonempty → ∃ x ∈ A, Source R A x)
    (cap : ∀ A : Finset V, ∀ x ∈ A, (outs R A x).card ≤ 3)
    (size : 9 ≤ Fintype.card V) (hi : 5 ≤ (inners R univ).card)
    (sk : (sinks R univ).card ≤ 3)
    (G : U → U → Prop) (P Q : Finset U)
    (bounded : ∀ A : Finset V, 8 ≤ A.card → A.card ≤ 13 → 5 ≤ (inners R A).card →
       (sinks R A).card ≤ 3 → ∃ B ⊆ A, B.card = 7 ∧ Terminal R A B ∧ Fits R G B P)
    (room : 2*(Fintype.card V-7)-2 ≤ Q.card)
    (ih : ∀ A : Finset V, 2 ≤ A.card → A.card < Fintype.card V →
      2*A.card-2 ≤ Q.card → Fits R G A Q)
    (sep : Disjoint P Q) (cross : ∀ q ∈ Q, ∀ p ∈ P, G q p) :
    ∃ f : V → U, Function.Injective f ∧ ∀ x y, R x y → G (f x) (f y) := by
  have h8 : 8 ≤ (univ : Finset V).card := by rw [card_univ]; omega
  obtain ⟨B,_,h7,ht,hfit⟩ := terminal_seven_of_bounded R univ asym
    (fun A _ => acyc A) (fun A _ => cap A) h8 hi sk G P (fun A _ => bounded A)
  exact SumnerLocal.Round103.seven R G B P Q _ rfl size h7 room ih sep cross
    (fun x hx y => ht x hx y (mem_univ _)) hfit

set_option linter.hashCommand false
#print axioms terminal_seven_of_bounded
#print axioms cut_of_bounded
end SumnerLocal.Round104
