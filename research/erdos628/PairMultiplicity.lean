import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card

/-!
# Covering subsets of codimension two with a prescribed multiplicity
Rafael Jerônimo de Lima e Silva with Codex. Auxiliary result for Erdős 628.
Each witness misses at least one point. If every subset obtained by deleting
two points has at least k witnesses, assigning one missed point per witness
reduces the bound to an integer problem on the two smallest fibres.
-/
namespace PairMultiplicity
open Finset
variable {V X : Type*} [DecidableEq X] (R : V → X → Prop) [DecidableRel R]

theorem lowerBound (U : Finset V) (Q : Finset X) (q : 2 ≤ Q.card)
    (miss : ∀ v ∈ U, ∃ x ∈ Q, ¬ R v x) {k : ℕ}
    (cov : ∀ P ⊆ Q, P.card = Q.card - 2 → k ≤ (U.filter fun v => ∀ x ∈ P, R v x).card) :
    k + (Q.card - 2) * ((k + 1) / 2) ≤ U.card := by
  classical
  obtain ⟨z,m⟩ := card_pos.mp (show 0 < Q.card by omega)
  have get (v) : ∃ x ∈ Q, v ∈ U → ¬ R v x := by
    by_cases a : v ∈ U
    · obtain ⟨x,l,n⟩ := miss v a
      exact ⟨x,l,fun _ => n⟩
    exact ⟨z,m,fun b => (a b).elim⟩
  choose f h n using get
  let r := fun i => (U.filter fun v => f v = i).card
  have total : U.card = ∑ i ∈ Q, r i :=
    card_eq_sum_card_fiberwise (f := f) (fun v _ => h v)
  have low (a) (b) (x : a ∈ Q) (y : b ∈ Q) (ne : a ≠ b) : k ≤ r a + r b := by
    let P := Q \ {a,b}
    have l : ({a,b} : Finset X) ⊆ Q := insert_subset x (singleton_subset_iff.mpr y)
    have c : P.card = Q.card - 2 := by
      unfold P
      rw [card_sdiff_of_subset l,card_insert_of_notMem (by simpa using ne),card_singleton]
    have sub : (U.filter fun v => ∀ t ∈ P, R v t) ⊆
        (U.filter fun v => f v = a) ∪ (U.filter fun v => f v = b) := by
      intro v t
      obtain ⟨u,d⟩ := mem_filter.mp t
      have e : f v ∈ ({a,b} : Finset X) := by
        by_contra w
        exact n v u (d _ (mem_sdiff.mpr ⟨h v,w⟩))
      rcases mem_insert.mp e with s|s
      · exact mem_union_left _ (mem_filter.mpr ⟨u,s⟩)
      exact mem_union_right _ (mem_filter.mpr ⟨u,mem_singleton.mp s⟩)
    exact (cov _ sdiff_subset c).trans ((card_le_card sub).trans (card_union_le _ _))
  obtain ⟨a,t,g⟩ := exists_min_image Q r ⟨z,m⟩
  have bound : (Q.card - 1) * max (r a) (k - r a) ≤ ∑ v ∈ Q.erase a, r v := by
    have b : ∑ _i ∈ Q.erase a, max (r a) (k - r a) = (Q.card - 1) * max (r a) (k - r a) := by
      simp [card_erase_of_mem t]
    rw [← b]
    exact sum_le_sum (fun i l => max_le (g i (mem_erase.mp l).2)
      (Nat.sub_le_iff_le_add.mpr (low i a (mem_erase.mp l).2 t (mem_erase.mp l).1)))
  rw [← add_sum_erase _ r t] at total
  have q' : Q.card - 1 = Q.card - 2 + 1 := by omega
  have l : (k + 1) / 2 ≤ max (r a) (k - r a) := by omega
  have prod := Nat.mul_le_mul_left (Q.card - 2) l
  rw [q',Nat.add_mul,one_mul] at bound
  omega
end PairMultiplicity
