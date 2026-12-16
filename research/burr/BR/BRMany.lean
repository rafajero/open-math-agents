import BRResidual
namespace BurrP1.Twin.Spine.Multi.Seven
open Finset SimpleGraph Thirteen
open OMA.S_opg_oriented_trees_in_n_chromatic_digraphs
open scoped Classical
variable {V : Type} [Fintype V] [DecidableEq V] (A : V → V → Prop) [DecidableRel A]
  (ori : ∀ x y,A x y → ¬ A y x) {c b k m n t j r s : ℕ}
set_option maxHeartbeats 1800000
include ori in
theorem several (a : Fin t → Fin c) (w : Fin b → Fin t)
    (hc : 0<c) (ht : 0<t) (ai : Function.Injective a)
    (onto : Function.Surjective w) (pos : ∀ z,(a z).val < j)
    (bound : j ≤ allowance t+2+s)
    (chi : ((2*(c+t+b+1)-2+s : ℕ) : ℕ∞) ≤ (fromRel A).chromaticNumber) :
    ∃ f : Tree (c+1) t 0 b → V, Function.Injective f ∧
      ∀ x y, Edge (fun z => (a z).succ) Fin.elim0 w x y → A (f x) (f y) := by
  unfold allowance at bound
  let m := c+t+b-1
  have sz : m+2=c+t+b+1 := by unfold m;omega
  have tb : t≤b := by simpa using Fintype.card_le_of_surjective w onto
  obtain ⟨F,exp,thin⟩ := reserve A ori (D:=b+c-1) ht
  by_cases pal : Density.colours A F (c+2*(t+b)+s)
  · rw [show 2*(c+t+b+1)-2+s=2*m+1+s+1 by omega] at chi
    obtain ⟨Z,_,bad,deg⟩ := Density.core A ori (p:=2*m+1+s) (by omega) chi
    have allDeg (x) (hx : x∈Z) :
        2*m+1+s ≤ (inc A univ x).card+(out A univ x).card :=
      (deg _ hx).trans (Nat.add_le_add (liftOut (Thirteen.flip A) x Z) (liftOut A x Z))
    have high : ∀ x ∈ Z \ F,m < (inc A univ x).card := by
      intro x hx
      obtain ⟨xZ,xF⟩ := mem_sdiff.mp hx
      have := allDeg x xZ
      have := (thin x xF).2
      omega
    rcases account A ori Z F hc (j:=j) thin bad pal (by omega) with path | ⟨U,sub,ne,pay⟩
    · exact restoreLate A F a w Fin.elim0 hc onto exp (prepare A ori Z F a hc ai pos sz high path)
    obtain ⟨x,hx⟩ := ne
    have low (y) (hy : y ∈ U) : b+c ≤ (inc A U y).card ∧ (out A U y).card ≤ b+c := by
      obtain ⟨e,l,_⟩ := pay _ hy
      have := (thin y (mem_sdiff.mp (sub hy)).2).2
      constructor <;> omega
    have := (balance A U _ low x hx).2
    have := (pay x hx).2.1
    omega
  exact restoreLate A F a w Fin.elim0 hc onto exp
    (inside A ori F a hc (fun z => by have := pos z;omega) pal)
#print axioms several
end BurrP1.Twin.Spine.Multi.Seven
