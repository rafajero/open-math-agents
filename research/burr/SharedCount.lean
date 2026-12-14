import Pairs
namespace BurrP1.Twin.Spine
open Finset SimpleGraph
open scoped Classical
variable {V : Type} [DecidableEq V] {c : ℕ}

/-- When the same set of path positions needs leaves, each internal
    pair can supply at most one predecessor to their combined count. -/
theorem internalBudget (A : V → V → Prop) [DecidableRel A]
    (ori : ∀ x y, A x y → ¬ A y x) (S : Finset V) :
    2*(∑ x ∈ S, (inc A S x).card) + S.card ≤ S.card*S.card := by
  have bal : (∑ x ∈ S, (out A S x).card) = ∑ x ∈ S, (inc A S x).card := by
    simp only [out,inc,card_filter]
    exact sum_comm
  have b : (∑ x ∈ S, ((out A S x).card + (inc A S x).card + 1)) ≤ ∑ _x ∈ S, S.card := by
    refine sum_le_sum (fun x hx => ?_)
    have dis : Disjoint (out A S x) (inc A S x) :=
      Finset.disjoint_left.mpr (fun y h k => ori _ _ (mem_filter.mp h).2 (mem_filter.mp k).2)
    have sub : out A S x ∪ inc A S x ⊆ S.erase x := by
      intro y hy
      rcases mem_union.mp hy with h|h
      · obtain ⟨u,e⟩ := mem_filter.mp h
        exact mem_erase.mpr ⟨fun eq => by subst y;exact ori _ _ e e,u⟩
      obtain ⟨u,e⟩ := mem_filter.mp h
      exact mem_erase.mpr ⟨fun eq => by subst y;exact ori _ _ e e,u⟩
    have := card_le_card sub
    rw [card_union_of_disjoint dis] at this
    have := card_erase_add_one hx
    omega
  simp only [sum_add_distrib,bal,sum_const,smul_eq_mul,mul_one] at b
  omega

/-- Upper bound on the sum of t distinct indices below c. -/
theorem indexBudget (s : Finset (Fin c)) :
    2*(∑ i ∈ s, i.val) + s.card*s.card + s.card ≤ 2*(s.card*c) := by
  let L := fun i : Fin c => s.filter (fun j => j < i)
  let G := fun i : Fin c => s.filter (fun j => i < j)
  have bal : (∑ i ∈ s, (L i).card) = ∑ i ∈ s, (G i).card := by
    simp only [L,G,card_filter];exact sum_comm
  have pairs : (∑ i ∈ s, ((L i).card+(G i).card+1)) = ∑ _i ∈ s, s.card := by
    apply sum_congr rfl
    intro i hi
    have eq : L i ∪ G i = s.erase i := by
      ext j;simp only [L,G,mem_union,mem_filter,mem_erase,ne_iff_lt_or_gt];tauto
    have dis : Disjoint (L i) (G i) := Finset.disjoint_left.mpr
      (fun j a b => (mem_filter.mp a).2.not_gt (mem_filter.mp b).2)
    rw [← card_union_of_disjoint dis,eq,card_erase_add_one hi]
  have bound : (∑ i ∈ s, (i.val+(G i).card+1)) ≤ ∑ _i ∈ s, c := by
    apply sum_le_sum
    intro i _
    let a := fun j : Fin c => j.val-(i.val+1)
    have le : (G i).card ≤ (range (c-(i.val+1))).card := by
      apply card_le_card_of_injOn a
      · intro j h
        have := (mem_filter.mp h).2
        apply mem_range.mpr
        unfold a;omega
      intro j hj k hk e
      have := (mem_filter.mp hj).2
      have := (mem_filter.mp hk).2
      unfold a at e
      exact Fin.ext (by omega)
    rw [card_range] at le
    omega
  simp only [sum_add_distrib,bal,sum_const,smul_eq_mul,mul_one] at pairs bound
  omega

theorem crowded (s : Finset (Fin c)) {d j : ℕ}
    (occ : 2*c+3*j ≤ 3*s.card+3*d) (jd : j ≤ d) (ne : s.Nonempty) :
    (∑ i ∈ s, i.val) + 2*(s.card*j) < s.card*s.card+2*(s.card*d) := by
  have mul := Nat.mul_le_mul_left s.card occ
  have lo := Nat.mul_le_mul_left s.card jd
  have := indexBudget s
  have := card_pos.mpr ne
  rw [Nat.mul_add,Nat.mul_add,Nat.mul_left_comm _ 2,Nat.mul_left_comm _ 3,
    Nat.mul_left_comm _ 3 s.card,Nat.mul_left_comm _ 3 d] at mul
  omega

#print axioms internalBudget
#print axioms indexBudget
#print axioms crowded
end BurrP1.Twin.Spine
