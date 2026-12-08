import DoubleStar
open Finset Sumner68
namespace Sumner70
variable {V W : Type} [DecidableEq V] (R : V → V → Prop) [DecidableRel R]
theorem high (S : Finset V) (T : Tour R) (n : Nat) (size : S.card=2*n) (pos : 0<n) :
    ∃ v∈S,n≤(inc R S v).card := by
  by_contra! small
  have eq : (∑ x ∈ S,(out R S x).card) = ∑ x ∈ S,(inc R S x).card := by
    simp only [out,inc,card_filter];exact sum_comm
  have lt := sum_lt_sum_of_nonempty (card_pos.mp (by omega : 0<S.card))
    (fun x hx => show (inc R S x).card < (out R S x).card by
      have := split R T hx;have := small x hx;omega)
  exact (ne_of_lt lt) eq.symm
theorem highOut (S : Finset V) (T : Tour R) (n : Nat) (size : S.card=2*n) (pos : 0<n) :
    ∃ v∈S,n≤(out R S v).card :=
  high (fun x y => R y x) S ⟨T.1,fun x y ne => T.2 y x ne.symm⟩ n size pos
variable {A B : Type}
theorem glue (T : Tour R) (v : V) (S : Finset V)
    (f : A → V) (g : B → V) (fi : Function.Injective f) (gi : Function.Injective g)
    (lf : ∀ i, f i∈inc R S v) (rg : ∀ j,g j∈out R S v) :
    Function.Injective (fun z : Option (A ⊕ B) => z.elim v (Sum.elim f g)) := by
  have fn (i) : f i ≠ v := fun e => T.1 v (by simpa [e] using (mem_filter.mp (lf i)).2)
  have gn (j) : g j ≠ v := fun e => T.1 v (by simpa [e] using (mem_filter.mp (rg j)).2)
  have fg (i j) : f i ≠ g j := fun e =>
    (T.2 v _ (gn j).symm).mp (mem_filter.mp (rg j)).2 (e ▸ (mem_filter.mp (lf i)).2)
  rintro (_|i|j) (_|k|l) e
  · rfl
  · exact (fn _ e.symm).elim
  · exact (gn _ e.symm).elim
  · exact (fn _ e).elim
  · exact congrArg (fun x => some (Sum.inl x)) (fi e)
  · exact (fg _ _ e).elim
  · exact (gn _ e).elim
  · exact (fg _ _ e.symm).elim
  · exact congrArg (fun x => some (Sum.inr x)) (gi e)
#print axioms glue
#print axioms high
#print axioms highOut
inductive TreeArc (L : A → A → Prop) (H : B → B → Prop) (P : A → Prop) (Q : B → Prop) :
    Option (A ⊕ B) → Option (A ⊕ B) → Prop
  | left {x y} : L x y → TreeArc L H P Q (some (.inl x)) (some (.inl y))
  | right {x y} : H x y → TreeArc L H P Q (some (.inr x)) (some (.inr y))
  | incoming {x} : P x → TreeArc L H P Q (some (.inl x)) none
  | outgoing {x} : Q x → TreeArc L H P Q none (some (.inr x))
theorem embedCut (T : Tour R) (v : V) (S : Finset V)
    (L : A → A → Prop) (H : B → B → Prop) (P : A → Prop) (Q : B → Prop)
    (f : A → V) (g : B → V) (fi : Function.Injective f) (gi : Function.Injective g)
    (lf : ∀ i, f i∈inc R S v) (rg : ∀ j,g j∈out R S v)
    (lm : ∀ x y,L x y → R (f x) (f y)) (rm : ∀ x y,H x y → R (g x) (g y)) :
    ∃ h : Option (A ⊕ B) → V, Function.Injective h ∧ ∀ x y,TreeArc L H P Q x y → R (h x) (h y) := by
  refine ⟨_,glue R T v S f g fi gi lf rg,?_⟩
  intro x y e
  cases e with
  | left e => exact lm _ _ e
  | right e => exact rm _ _ e
  | incoming e => exact (mem_filter.mp (lf _)).2
  | outgoing e => exact (mem_filter.mp (rg _)).2
#print axioms embedCut
end Sumner70
