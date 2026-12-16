import BRRank
import BRInner
namespace BurrP1.Twin.Spine.Multi.Seven
open Finset SimpleGraph Thirteen
open OMA.S_opg_oriented_trees_in_n_chromatic_digraphs
open scoped Classical
variable {V : Type} [Fintype V] [DecidableEq V] (A : V → V → Prop) [DecidableRel A]
  (ori : ∀ x y,A x y → ¬ A y x) {c b k m n t j r s : ℕ}
set_option maxHeartbeats 1800000

/-- Near-regular obstruction in the reversed, asymmetric host. -/
def Gap (D : ℕ) (U : Finset V) : Prop :=
  U.Nonempty ∧ ∀ x ∈ U,
    (out A univ x).card ≤ D ∧
    2*D ≤ (inc A U x).card + (out A univ x).card + 1 ∧
    2*D+5 ≤ (inc A univ x).card + (out A univ x).card

def Placed (a : Fin 2 → Fin c) (w : Fin b → Fin 2) :=
  ∃ f : Tree (c+1) 2 0 b → V, Function.Injective f ∧
    ∀ x y, Edge (fun z => (a z).succ) Fin.elim0 w x y → A (f x) (f y)

include ori in
theorem splitRoute (a : Fin 2 → Fin c) (w : Fin b → Fin 2)
    (hc : 0<c) (ai : Function.Injective a)
    (onto : Function.Surjective w) (pos : ∀ z,(a z).val < j)
    (bound : j ≤ 7+s)
    (chi : ((2*(c+2+b+1)-2+s : ℕ) : ℕ∞) ≤ (fromRel A).chromaticNumber) :
    Placed A a w ∨
    ∃ U : Finset V, Gap A (b+c-1) U ∧ ∀ x ∈ U,
      2*(c+2+b+1)-2+s ≤ (inc A U x).card + (out A univ x).card + j := by
  have ht : 0<2 := by decide
  let m := c+2+b-1
  have sz : m+2=c+2+b+1 := by unfold m;omega
  have tb : 2≤b := by simpa using Fintype.card_le_of_surjective w onto
  obtain ⟨F,exp,thin⟩ := reserve A ori (D:=b+c-1) ht
  by_cases pal : Density.colours A F (c+2*(2+b)+s)
  · rw [show 2*(c+2+b+1)-2+s=2*m+1+s+1 by omega] at chi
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
    · exact .inl (restoreLate A F a w Fin.elim0 hc onto exp (prepare A ori Z F a hc ai pos sz high path))
    right
    refine ⟨U,⟨ne,?_⟩,?_⟩
    · intro x hx
      obtain ⟨xZ,xF⟩ := mem_sdiff.mp (sub hx)
      have := allDeg x xZ
      have := (thin x xF).2
      have := (pay _ hx).1
      refine ⟨by omega,by omega,by omega⟩
    intro x hx
    have := (pay _ hx).1
    omega
  exact .inl (restoreLate A F a w Fin.elim0 hc onto exp
    (inside A ori F a hc (fun z => by have := pos z;omega) pal))

include ori in
theorem widened (a : Fin 2 → Fin c) (w : Fin b → Fin 2)
    (hc : 0<c) (ai : Function.Injective a)
    (onto : Function.Surjective w) (pos : ∀ z,(a z).val < 6+s)
    (chi : ((2*(c+2+b+1)-2+s : ℕ) : ℕ∞) ≤ (fromRel A).chromaticNumber) :
    Placed A a w := by
  rcases splitRoute A ori a w hc ai onto pos (by omega) chi with ok|⟨U,⟨ne,deg⟩,pay⟩
  · exact ok
  by_cases short : c<3
  · exact six A ori a w Fin.elim0 hc ai (fun z => by unfold allowance;have := (a z).isLt;omega)
      onto ((Nat.cast_le.mpr (show 2*(c+2+b+1)-2 ≤ 2*(c+2+b+1)-2+s by omega)).trans chi)
  have low (x) (hx : x∈U) : b+c-1 ≤ (inc A U x).card ∧ (out A U x).card ≤ b+c-1 := by
    have := pay x hx
    have := (deg x hx).1
    have := liftOut A x U
    constructor <;> omega
  apply firstRegular A ori U ne (balance A U _ low) (m:=c+2+b-1) _ (by omega)
    a w Fin.elim0 ai (by omega) onto (fun x hx => (deg x hx).1)
  intro x hx
  have := (deg x hx).2.2
  have := (deg x hx).1
  omega

#print axioms splitRoute
#print axioms widened
end BurrP1.Twin.Spine.Multi.Seven
