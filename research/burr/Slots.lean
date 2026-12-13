import Reserve
namespace BurrP1.Twin.One
open Finset SimpleGraph JointEdge
open scoped Classical
variable {V : Type} [Fintype V] [DecidableEq V] (A : V → V → Prop) [DecidableRel A]
    (ori : ∀ v w, A v w → ¬ A w v) {m r s i j a b : ℕ}

include ori in
theorem slots {x y : V} {P Q U R : Finset V}
    (size : m = a+b+P.card+Q.card+i+j) (rs : R.card ≤ i+j)
    (ok : OK A m b y P) (sub : U ⊆ P) (ne : U.Nonempty) :
    ∃ z ∈ U, let n := (inc A univ z \ (coreSet x y P Q ∪ R)).card
             a+U.card ≤ n+P.card ∧ (High A m P → a+b ≤ n) := by
  obtain ⟨z,hz,lim⟩ := ok U sub ne
  refine ⟨z,hz,?_⟩
  let N := inc A univ z
  let B := coreSet x y P Q ∪ R
  let D := ({y} : Finset V).filter fun u => A u z
  have de : D.card = if A y z then 1 else 0 := by unfold D;rw [card_filter,sum_singleton]
  have cv : N ∩ B ⊆ insert x (D ∪ ((((P \ U) ∪ inc A U z) ∪ Q) ∪ R)) := by
    intro v hv
    obtain ⟨n,c⟩ := mem_inter.mp hv
    have e := (mem_filter.mp n).2
    simp only [B,coreSet,mem_union,mem_insert] at c
    simp only [mem_union,mem_insert,D,mem_filter,mem_singleton,mem_sdiff,inc]
    by_cases u : v ∈ U <;> tauto
  have eq := card_sdiff_add_card_inter N B
  constructor
  · have := (card_le_card cv).trans (card_insert_le _ _)
    have := card_union_le D ((((P \ U) ∪ inc A U z) ∪ Q) ∪ R)
    have := card_union_le (((P \ U) ∪ inc A U z) ∪ Q) R
    have := card_union_le ((P \ U) ∪ inc A U z) Q
    have := card_union_le (P \ U) (inc A U z)
    have := card_sdiff_add_card_eq_card sub
    change a+U.card ≤ (N \ B).card+P.card
    change _ ≤ N.card + b + P.card at lim
    omega
  intro h
  have hi : m < N.card := h z (sub hz)
  have zB : z ∈ B := by simp [B,coreSet,sub hz]
  have cv' : N ∩ B ⊆ B.erase z := by
    intro v hv
    obtain ⟨n,c⟩ := mem_inter.mp hv
    have e := (mem_filter.mp n).2
    exact mem_erase.mpr ⟨by rintro rfl;exact ori _ _ e e,c⟩
  have := card_le_card cv'
  have := card_erase_add_one zB
  have hB : B.card ≤ (coreSet x y P Q).card+R.card := card_union_le _ _
  have := card_insert_le x (insert y (P ∪ Q))
  have := card_insert_le y (P ∪ Q)
  have := card_union_le P Q
  unfold coreSet at hB
  change a+b ≤ (N \ B).card
  omega
#print axioms slots
end BurrP1.Twin.One
