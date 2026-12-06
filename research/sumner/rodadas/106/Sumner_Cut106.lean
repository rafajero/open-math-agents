import Sumner_Block106
import Sumner_Terminal103

namespace SumnerLocal.Round106
open Finset SumnerLocal.Round103
variable {V U : Type*} [Fintype V] [DecidableEq V]

theorem many_block (r : V → Finset V) (size : 7 ≤ (sinks r).card) : Block r := by
  classical
  obtain ⟨B,sub,num⟩ := le_card_iff_exists_subset_card.mp size
  let e := Fintype.equivFinOfCardEq (α:= ↥B) (by simpa using num)
  let f (x : V) : Fin 7 := if hx : x ∈ B then e ⟨x,hx⟩ else 0
  refine ⟨B,num,f,?_,?_⟩
  · intro x hx y hy eq
    simp only [f,dif_pos hx,dif_pos hy] at eq
    exact congrArg Subtype.val (e.injective eq)
  · intro x hx y hy
    have h : r x = ∅ := (mem_filter.mp (sub hx)).2
    simp [h] at hy

theorem five_or_more (r : V → Finset V)
    (budget : (∑ x, (r x).card) + 1 = Fintype.card V)
    (pos : ∀ x ∈ sinks r, 0 < incoming r x)
    (leaves : ((sinks r).filter fun x => incoming r x = 1).card = 2)
    (size : 5 ≤ (sinks r).card)
    (square : ∀ x y, x ≠ y → ((r x) ∩ (r y)).card ≤ 1) : Block r := by
  by_cases h : (sinks r).card=5
  · exact five_block r budget pos leaves h square
  by_cases j : (sinks r).card=6
  · exact six_block r budget pos leaves j
  exact many_block r (by omega)

theorem cut_of_block (r : V → Finset V) (block : Block r)
    (G : U → U → Prop) (P Q : Finset U)
    (p : Fin 7 → ↥P) (inj : Function.Injective p)
    (arcs : ∀ a b, pal a b → G (p a).val (p b).val)
    (size : 9 ≤ Fintype.card V) (room : 2*(Fintype.card V-7)-2 ≤ Q.card)
    (ih : ∀ A : Finset V, 2 ≤ A.card → A.card < Fintype.card V →
      2*A.card-2 ≤ Q.card → Fits (fun x y => y ∈ r x) G A Q)
    (sep : Disjoint P Q) (cross : ∀ q ∈ Q, ∀ z ∈ P, G q z) :
    ∃ f : V → U, Function.Injective f ∧ ∀ x y, y ∈ r x → G (f x) (f y) := by
  obtain ⟨B,h7,f,one,edge⟩ := block
  apply seven (fun x y => y ∈ r x) G B P Q _ rfl size h7 room ih sep cross
    (fun x hx y h => (edge x hx y h).1)
  exact ⟨fun x => p (f x.val),
    fun x y eq => Subtype.ext (one x.val x.2 y.val y.2 (inj eq)),
    fun x y h => arcs _ _ (edge x.val x.2 y.val h).2⟩

set_option linter.hashCommand false
#print axioms many_block
#print axioms five_or_more
#print axioms cut_of_block
end SumnerLocal.Round106
