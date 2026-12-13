import Flex
open Finset
namespace SumnerLowDegree.Recycle
open Run Triple Degrees
variable {V : Type} [DecidableEq V] (R : V → V → Prop)

noncomputable def back (P : Finset V) (x : V) : Finset V := by
  classical
  exact P.filter fun y => R x y ∧ ∃ p ∈ P, R p x ∧ R p y

theorem refund (T : Tour R) (Q D : Finset V) (sub : D ⊆ Q) (l : ℕ) :
    2*l*D.card ≤ 2*(∑ x ∈ D, (back R (Q.erase x) x).card) + l*(l+1) + 2*D.card := by
  classical
  let B (x : V) := (out R D x) \ back R (Q.erase x) x
  have apart : (D : Set V).PairwiseDisjoint B := by
    intro x hx z hz ne
    apply disjoint_left.mpr
    intro y a b
    obtain ⟨i,j⟩ := mem_sdiff.mp a
    obtain ⟨m,n⟩ := mem_sdiff.mp b
    obtain ⟨yd,xy⟩ := mem_filter.mp i
    have zy := (mem_filter.mp m).2
    by_cases k : R x z
    · exact n (mem_filter.mpr ⟨mem_erase.mpr ⟨fun e => T.1 z (e ▸ zy),sub yd⟩,
        zy,x,mem_erase.mpr ⟨ne,sub hx⟩,k,xy⟩)
    exact j (mem_filter.mpr ⟨mem_erase.mpr ⟨fun e => T.1 x (e ▸ xy),sub yd⟩,
      xy,z,mem_erase.mpr ⟨ne.symm,sub hz⟩,(T.2 z x ne.symm).mpr k,zy⟩)
  have small : ∑ x ∈ D, (B x).card ≤ D.card := by
    rw [← card_biUnion apart]
    exact card_le_card (biUnion_subset.mpr fun x _ => sdiff_subset.trans (filter_subset _ _))
  have a := sum_le_sum (s:=D) (fun x _ => diff_room (out R D x) (back R (Q.erase x) x))
  rw [sum_add_distrib] at a
  have t := Weighted.total R T D
  unfold B at small
  have sq : 2*l*D.card + D.card ≤ D.card*D.card + l*(l+1) := by
    by_cases h : l < D.card
    · have r := Nat.mul_le_mul (show l+1 ≤ D.card by omega) (show 0 ≤ D.card-l by omega)
      have e := Nat.sub_add_cancel (show l ≤ D.card by omega)
      have g := congrArg (fun n => D.card*n) e
      have f := congrArg (fun n => (l+1)*n) e
      have z := Nat.mul_le_mul_right (D.card-l) (show l+1 ≤ D.card by omega)
      grind
    have e := Nat.sub_add_cancel (show D.card ≤ l by omega)
    have g := congrArg (fun n => D.card*n) e
    have f := congrArg (fun n => (l+1)*n) e
    have z := Nat.mul_le_mul_right (l-D.card) (show D.card ≤ l+1 by omega)
    grind
  omega

theorem exchange (S : Finset V) (k : ℕ) (f : Finset V → V → ℕ) :
    ∑ P ∈ S.powersetCard k, ∑ x ∈ S \ P, f P x =
    ∑ Q ∈ S.powersetCard (k+1), ∑ x ∈ Q, f (Q.erase x) x := by
  rw [sum_sigma' _ (fun P => S \ P) f,sum_sigma' (S.powersetCard (k+1)) (fun Q => Q) (fun Q x => f (Q.erase x) x)]
  refine sum_bij' (fun a _ => ⟨insert a.2 a.1,a.2⟩) (fun a _ => ⟨a.1.erase a.2,a.2⟩) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨P,x⟩ h
    obtain ⟨hp,hx⟩ := mem_sigma.mp h
    obtain ⟨s,c⟩ := mem_powersetCard.mp hp
    obtain ⟨a,b⟩ := mem_sdiff.mp hx
    exact mem_sigma.mpr ⟨mem_powersetCard.mpr ⟨insert_subset a s,by simp [b,c]⟩,mem_insert_self _ _⟩
  · rintro ⟨Q,x⟩ h
    obtain ⟨hq,hx⟩ := mem_sigma.mp h
    obtain ⟨s,c⟩ := mem_powersetCard.mp hq
    exact mem_sigma.mpr ⟨mem_powersetCard.mpr ⟨(erase_subset _ _).trans s,
      by rw [card_erase_of_mem hx,c]; omega⟩,mem_sdiff.mpr ⟨s hx,notMem_erase _ _⟩⟩
  · rintro ⟨P,x⟩ h; simp [erase_insert (mem_sdiff.mp (mem_sigma.mp h).2).2]
  · rintro ⟨Q,x⟩ h; simp [insert_erase (mem_sigma.mp h).2]
  · rintro ⟨P,x⟩ h; simp [erase_insert (mem_sdiff.mp (mem_sigma.mp h).2).2]

#print axioms refund
#print axioms exchange
end SumnerLowDegree.Recycle
