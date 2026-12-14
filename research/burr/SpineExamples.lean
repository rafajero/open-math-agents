import SpineComb
namespace BurrP1.Twin.Spine
open Finset SimpleGraph
open OMA.S_opg_oriented_trees_in_n_chromatic_digraphs

/-- One parent with one private leaf at every spine vertex.
    This gives n-1 mixed vertices for arbitrary n. -/
theorem growing {V : Type} [Fintype V] (D : Digraph V) (n : ℕ) (hn : 0 < n)
    (chi : ((6*n-2 : ℕ) : ℕ∞) ≤ (fromRel D.Adj).chromaticNumber) :
    ∃ x p y : Fin n → V, Function.Injective (Sum.elim (Sum.elim x p) y) ∧
      (∀ i j, i.val+1=j.val → D.Adj (x i) (x j)) ∧
      ∀ i, D.Adj (p i) (x i) ∧ D.Adj (p i) (y i) := by
  have front : Front (id : Fin n → Fin n) := by
    intro i
    let S := univ.filter (fun z : Fin n => i.val ≤ z.val)
    let L := univ.filter (fun z : Fin n => z.val < i.val)
    have lower : i.val ≤ L.card := by
      let f := fun j : Fin i.val => (⟨j.val,by omega⟩ : Fin n)
      have inj : Function.Injective f := fun x y e => Fin.ext (congrArg (Fin.val : Fin n → ℕ) e)
      have sub : univ.image f ⊆ L := image_subset_iff.mpr
        (fun j _ => mem_filter.mpr ⟨mem_univ _,j.isLt⟩)
      have := card_le_card sub
      rw [card_image_of_injective _ inj,card_univ,Fintype.card_fin] at this
      exact this
    have dis : Disjoint S L := Finset.disjoint_left.mpr (fun z a b =>
      (not_lt_of_ge (mem_filter.mp a).2) (mem_filter.mp b).2)
    have upper := card_le_univ (S ∪ L)
    rw [card_union_of_disjoint dis,Fintype.card_fin] at upper
    change S.card + i.val ≤ n
    omega
  obtain ⟨f,fi,fe⟩ := embed D (id : Fin n → Fin n) (Fin.elim0 : Fin 0 → Fin n)
    (id : Fin n → Fin n) hn hn front Function.surjective_id
    (by rw [show 2*(n+n+0+n)-2=6*n-2 by omega];exact chi)
  let x := fun i : Fin n => (Sum.inl (.inl i) : Tree n n 0 n)
  let p := fun i : Fin n => (Sum.inl (.inr (.inl i)) : Tree n n 0 n)
  let y := fun i : Fin n => (Sum.inr i : Tree n n 0 n)
  refine ⟨f ∘ x,f ∘ p,f ∘ y,?_,fun i j a => fe (x i) (x j) a,
    fun i => ⟨fe (p i) (x i) rfl,fe (p i) (y i) rfl⟩⟩
  rintro ((i|i)|i) ((j|j)|j) e <;> simp [x,p,y,fi.eq_iff] at e ⊢ <;> exact e

namespace Limit
abbrev W := Fin 12
/- Higher to lower, except two pairs incident with 3 in the spine
   or the edge set from 3 to the vertices above 5. -/
def A (x y : W) : Prop :=
  if y.val=3 then x.val=0 ∨ x.val=1 ∨ x.val=4 ∨ x.val=5
  else if x.val=3 then y.val=2 ∨ 6 ≤ y.val
  else y.val < x.val

instance : DecidableRel A := fun x y => by unfold A;split <;> infer_instance

def p (i : Fin 5) : W := ⟨i.val,by omega⟩
def u : Fin 2 → Fin 5 := fun _ => 3

theorem tournament (x y : W) (ne : x ≠ y) : A x y ↔ ¬A y x := by
  have h : x.val ≠ y.val := fun e => ne (Fin.ext e)
  unfold A;split_ifs <;> omega

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 6000 in
theorem shortfall : ¬ Spacing u ∧
    (∀ i : Fin 5, 11 ≤ 2*(inc A univ (p i)).card + i.val) ∧
    (∀ i j : Fin 5, i.val+1=j.val → A (p j) (p i)) ∧
    (inc A univ (p 3) \ univ.image p).card = 1 := by
  unfold Spacing
  decide

/-- A different placement works. The local obstruction does not refute Burr. -/
theorem another :
    ([5,6,7,8,9,10,11] : List W).Nodup ∧ A 6 5 ∧ A 7 6 ∧ A 8 7 ∧ A 9 8 ∧ A 10 8 ∧ A 11 8 := by
  decide
end Limit
#print axioms growing
#print axioms Limit.tournament
#print axioms Limit.shortfall
#print axioms Limit.another
end BurrP1.Twin.Spine
