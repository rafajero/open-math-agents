import Sumner_Terminal103
import Sumner_Check104

namespace SumnerLocal.Round107
open Finset SumnerLocal.Round103
def motion (a b x : Fin 7) : Fin 7 := a*x+b
def unit (a : Fin 7) : Prop := a=1 ∨ a=2 ∨ a=4
instance (a : Fin 7) : Decidable (unit a) := inferInstanceAs (Decidable (_ ∨ _ ∨ _))
def pal (x y : Fin 7) := SumnerLocal.Round104.Census.adjacent x.val y.val = true
instance (x y : Fin 7) : Decidable (pal x y) := inferInstanceAs (Decidable (_ = true))
set_option maxRecDepth 200000
set_option maxHeartbeats 300000000

theorem motion_ok : ∀ a b : Fin 7, unit a →
    (∀ x y : Fin 7, motion a b x = motion a b y → x=y) ∧
    (∀ x y : Fin 7, pal x y → pal (motion a b x) (motion a b y)) := by decide

theorem pair_motion : ∀ x y u v : Fin 7, x≠y → u≠v →
    ∃ a b : Fin 7, unit a ∧
      ((motion a b x=u ∧ motion a b y=v) ∨ (motion a b x=v ∧ motion a b y=u)) := by decide

private theorem shift_cancel : ∀ x b : Fin 7, b = (x+b)-x := by decide

/-- Each boundary demand forbids at most one cyclic shift when the hosting
exterior misses just one colour. -/
theorem avoid_six {I : Type*} (A : Finset I) (src forbidden : I → Fin 7)
    (bound : A.card ≤ 6) : ∃ b : Fin 7, ∀ i ∈ A, src i + b ≠ forbidden i := by
  classical
  let K := A.image (fun i => forbidden i - src i)
  have h := Finset.card_image_le (s:=A) (f:=fun i => forbidden i - src i)
  have n : (univ : Finset (Fin 7)).card = 7 := by decide
  have ex : ¬ (univ : Finset (Fin 7)) ⊆ K := by
    intro sub
    have z := card_le_card sub
    change _ ≤ (A.image _).card at z
    omega
  obtain ⟨b,_,hb⟩ := Finset.not_subset.mp ex
  refine ⟨b,fun i hi eq => hb ?_⟩
  have e : b = forbidden i - src i := by rw [← eq]; exact shift_cancel _ _
  exact e ▸ mem_image_of_mem _ hi

/-- The component incidence graph is a tree. Any singleton component of
the seven-set with just one boundary edge is a sink leaf in the whole tree. -/
theorem component_bound (p q singleton leaf : Nat)
    (space : 2*p ≤ 7+singleton) (extra : singleton ≤ leaf+(q-1))
    (profile : leaf ≤ 2) (pos : 0<q) : 2*p ≤ q+8 := by omega

/-- Integral spare-site bookkeeping. d is the number of required positive
slots once the complement is embedded component by component. -/
theorem spare_slots (m q s r d : Nat) (m3 : 3 ≤ m) (q2 : 2 ≤ q)
    (sizes : s ≤ q) (single : s=q → m=q) (r4 : r ≤ 4)
    (defd : d = (r+2+s)-(2*q)) :
    (q=2 → d ≤ r-1) ∧
    (3 ≤ q → d ≤ 2 ∨ (q=3 ∧ s=3 ∧ m=3 ∧ r=4 ∧ d=3)) ∧
    (r≤1 → d=0) ∧ (r≤2 → d≤1) := by omega

/-- Glue after the actual crossing edges have been checked. Unlike a uniform
cut this permits an exceptional host vertex to miss several block colours. -/
theorem glue_actual {W U : Type*} [Fintype W] [DecidableEq W]
    (D : W → W → Prop) (G : U → U → Prop) (B : Finset W) (P H : Finset U)
    (disj : Disjoint P H) (term : ∀ x ∈ B, ∀ y, D x y → y ∈ B)
    (a : B → P) (b : ↥(Bᶜ) → H) (ia : Function.Injective a) (ib : Function.Injective b)
    (inside : ∀ x y, D x.val y.val → G (a x).val (a y).val)
    (outside : ∀ x y, D x.val y.val → G (b x).val (b y).val)
    (links : ∀ x y, D x.val y.val → G (b x).val (a y).val) :
    ∃ f : W → U, Function.Injective f ∧ ∀ x y, D x y → G (f x) (f y) := by
  classical
  let f (x : W) := if hx : x ∈ B then (a ⟨x,hx⟩).val else (b ⟨x,mem_compl.mpr hx⟩).val
  refine ⟨f,?_,?_⟩
  · intro x y h
    by_cases hx : x ∈ B <;> by_cases hy : y ∈ B <;> simp only [f,dif_pos,dif_neg,hx,hy] at h
    · exact congrArg Subtype.val (ia (Subtype.ext h))
    · exact (disjoint_left.mp disj (a ⟨x,hx⟩).2 (h.symm ▸ (b ⟨y,mem_compl.mpr hy⟩).2)).elim
    · exact (disjoint_left.mp disj (a ⟨y,hy⟩).2 (h ▸ (b ⟨x,mem_compl.mpr hx⟩).2)).elim
    · exact congrArg Subtype.val (ib (Subtype.ext h))
  · intro x y h
    by_cases hx : x ∈ B <;> by_cases hy : y ∈ B <;> simp only [f,dif_pos,dif_neg,hx,hy]
    · exact inside _ _ h
    · exact (hy (term x hx y h)).elim
    · exact links _ _ h
    · exact outside _ _ h

set_option linter.hashCommand false
#print axioms motion_ok
#print axioms pair_motion
#print axioms avoid_six
#print axioms component_bound
#print axioms spare_slots
#print axioms glue_actual
end SumnerLocal.Round107
