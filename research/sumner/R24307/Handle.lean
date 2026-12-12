import Mixed
open Finset
namespace SumnerLowDegree.Bridge
open Degrees

theorem handle_arithmetic (q : ℕ) (hq : 200 ≤ q) :
    let s := 4*q-98
    let t := q+36
    2*t+5 ≤ s ∧ (2*t+1)*(t+1) < (s-2)*(s-1-2*t) ∧
      2*60+s ≤ 4*q+22 := by
  dsimp
  refine ⟨by omega,?_,by omega⟩
  have r := Nat.sub_add_cancel (show 98 ≤ 4*q by omega)
  have e := Nat.sub_add_cancel (show 2 ≤ 4*q-98 by omega)
  have h := Nat.sub_add_cancel (show 1 ≤ 4*q-98 by omega)
  have g := Nat.sub_add_cancel (show 2*(q+36) ≤ 4*q-98-1 by omega)
  have u : 4*q-98-2+100=4*q := by omega
  have v : 4*q-98-1-2*(q+36)+171=2*q := by omega
  have a := congrArg (fun x => x*(4*q-98-1-2*(q+36))) u
  have b := congrArg (fun x => x*q) v
  have m := Nat.mul_le_mul_right q hq
  grind

variable {V : Type} [DecidableEq V] (R : V → V → Prop) [DecidableRel R]
theorem handle_centers (T : Tour R) (F : Finset V) (q : ℕ) (hq : 200 ≤ q)
    (room : 4*q+21 ≤ F.card) :
    ∃ x z y : V, ∃ A B : Finset V,
      x ∈ F ∧ z ∈ F ∧ y ∈ F ∧ R x z ∧ R x y ∧ R z y ∧
      60 ≤ (inc R F x).card ∧ 60 ≤ (inc R F z).card ∧ 60 ≤ (inc R F y).card ∧
      A.card=q+36 ∧ B.card=q+36 ∧ Disjoint A B ∧
      A ⊆ out R F y ∧ B ⊆ out R F z ∧ Disjoint (A ∪ B) {x,z,y} := by
  let L := F.filter fun v => (inc R F v).card < 60
  have few : L.card < 120 := FanReservoir.low_score_card_lt_on
    (fun a b => R b a) (Reversal.reverseTour R T) F (by decide : 0 < 60)
  have a : F.card ≤ (F \ L).card + L.card := card_le_card_sdiff_add_card
  obtain ⟨S,ss,sc⟩ := exists_subset_card_eq (show 4*q-98 ≤ (F \ L).card by omega)
  have sub : S ⊆ F := ss.trans sdiff_subset
  have hi (v : V) (h : v ∈ S) : 60 ≤ (inc R F v).card := le_of_not_gt
    fun k => (mem_sdiff.mp (ss h)).2 (mem_filter.mpr ⟨sub h,k⟩)
  obtain ⟨x,hx,z,hz,y,hy,A,B,xz,xy,zy,ca,cb,d,sa,sb,free⟩ :=
    Weighted.realize R T S (q+36) (by rw [sc]; exact (handle_arithmetic q hq).1)
      (by rw [sc]; exact (handle_arithmetic q hq).2.1)
  exact ⟨x,z,y,A,B,sub hx,sub hz,sub hy,xz,xy,zy,hi _ hx,hi _ hz,hi _ hy,
    ca,cb,d,sa.trans (filter_subset_filter _ sub),sb.trans (filter_subset_filter _ sub),free⟩

theorem surviving (T : Tour R) (F A L P : Finset V) (y : V) (q : ℕ)
    (list : A ⊆ out R F y) (size : A.card=q+36)
    (own : P ⊆ inc R F y) (other : L.card ≤ 36) :
    q ≤ (A \ (P ∪ L)).card := by
  have i : A ∩ (P ∪ L) ⊆ L := by
    intro x hx
    obtain ⟨m,n⟩ := mem_inter.mp hx
    rcases mem_union.mp n with p|p
    · have xy := (mem_filter.mp (own p)).2
      exact ((T.2 x y (by rintro rfl; exact T.1 _ xy)).mp xy (mem_filter.mp (list m)).2).elim
    exact p
  have := card_le_card i
  have h := card_sdiff_add_card_inter A (P ∪ L)
  omega
#print axioms handle_arithmetic
#print axioms handle_centers
#print axioms surviving
end SumnerLowDegree.Bridge
