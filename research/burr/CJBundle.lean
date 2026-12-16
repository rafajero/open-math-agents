import CIBundle
/- Burr • P02.1.4 L13.5 • CJ • Rafael Jerônimo de Lima e Silva (@rafajero) with Codex. Partial results. -/
-- CJRoute
namespace BurrP1.Twin.Spine.Multi.Seven.Eight.Nine
open Finset SimpleGraph Thirteen
open OMA.S_opg_oriented_trees_in_n_chromatic_digraphs
open scoped Classical
variable {V : Type} [Fintype V] [DecidableEq V] (A : V → V → Prop) [DecidableRel A]
  (ori : ∀ x y,A x y → ¬ A y x) {c b s : ℕ}
set_option maxHeartbeats 3200000

include ori in
theorem atNine (a : Fin 2 → Fin c) (w : Fin b → Fin 2)
    (ai : Function.Injective a) (onto : Function.Surjective w)
    (u v : Fin 2) (ne : u≠v) (lt : (a u).val < (a v).val) (last : (a v).val=s+8)
    (pos : ∀ z,(a z).val<s+9)
    (chi : ((2*(c+2+b+1)-2+s : ℕ) : ℕ∞) ≤ (fromRel A).chromaticNumber) :
    Placed A a w := by
  have hb : 2≤b := by simpa using Fintype.card_le_of_surjective w onto
  obtain ⟨F,exp,thin⟩ := reserve A ori (D:=b+c-1) (by decide : 0<2)
  by_cases pal : Density.colours A F (c+2*(2+b)+s)
  · rw [show 2*(c+2+b+1)-2+s=2*(b+c-1)+5+s+1 by omega] at chi
    obtain ⟨Z,_,bad,deg⟩ := Density.core A ori (p:=2*(b+c-1)+5+s) (by omega) chi
    have hi : ∀ x∉F,(out A univ x).card ≤ b+c-1 := fun x hx => (thin x hx).2
    have high : ∀ x ∈ Z \ F,c+b+2 ≤ (inc A univ x).card := by
      intro x hx
      obtain ⟨xZ,xF⟩ := mem_sdiff.mp hx
      have d : 2*(b+c-1)+5+s ≤ (inc A univ x).card+(out A univ x).card :=
        (deg _ xZ).trans (Nat.add_le_add (liftOut (Thirteen.flip A) x Z) (liftOut A x Z))
      have := hi x xF
      omega
    obtain ⟨H,group⟩ := chooseCollective A ori Z F (b+c-1) s (a u).val
    by_cases run : SpinePath A (Z \ (F ∪ H)) (coins A F H s) (s+9) c
    · exact fullPath A ori Z F H exp (fun y hy =>
        ⟨(mem_sdiff.mp (group.sub hy)).2, (group.degree y hy).ge,
          fun f hf => (group.apart y hy f hf).symm⟩) high a w onto u v ne lt last run
    exact colourFinish A ori Z F H a w ai onto u v ne lt last exp high hi bad pal group run
  exact insideNine A ori F a w (by omega) ai onto pos exp pal

#print axioms atNine
end BurrP1.Twin.Spine.Multi.Seven.Eight.Nine
-- CJFinish
namespace BurrP1.Twin.Spine.Multi.Seven.Eight.Nine
open Finset SimpleGraph Thirteen
open OMA.S_opg_oriented_trees_in_n_chromatic_digraphs
open scoped Classical
variable {V : Type} [Fintype V] [DecidableEq V] (A : V → V → Prop) [DecidableRel A]
  (ori : ∀ x y,A x y → ¬ A y x) {c b k m n t j r s l : ℕ}
set_option maxHeartbeats 3200000
include ori in
theorem strongNine (a : Fin 2 → Fin c) (w : Fin b → Fin 2)
    (hc : 0<c) (ai : Function.Injective a) (onto : Function.Surjective w)
    (pos : ∀ z,(a z).val < s+9)
    (chi : ((2*(c+2+b+1)-2+s : ℕ) : ℕ∞) ≤ (fromRel A).chromaticNumber) :
    Placed A a w := by
  by_cases old : ∀ z,(a z).val < s+8
  · exact strongPair A ori a w hc ai onto old chi
  push Not at old
  obtain ⟨v,hv⟩ := old
  obtain ⟨u,ne⟩ := exists_ne v
  have diff : (a u).val ≠ (a v).val := fun e => ne (ai (Fin.ext e))
  have hi := pos v
  have low := pos u
  exact atNine A ori a w ai onto u v ne (by omega) (by omega) pos chi
#print axioms strongNine
end BurrP1.Twin.Spine.Multi.Seven.Eight.Nine
