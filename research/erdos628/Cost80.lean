import Binary80
namespace E628.Cuts80
open Finset E628.Block E628.Six79
variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
variable {Y P C E D : Finset V} {a b c d : V} {k : ℕ}

theorem cost (s : D ⊆ P) (h : rk G (P \ C) ≤ k) :
    rk G D ≤ rk G (D ∩ C) + k := by
  have t : D ⊆ D ∩ C ∪ (P \ C) := by
    intro v hv
    by_cases j : v ∈ C
    · exact mem_union_left _ (mem_inter.mpr ⟨hv,j⟩)
    · exact mem_union_right _ (mem_sdiff.mpr ⟨s hv,j⟩)
  exact ((rmono G t).trans (runion G _ _)).trans (Nat.add_le_add_left h _)

theorem commonCost (e : G.Adj a b) (h : G.Adj c d)
    (sep : Disjoint ({a,b} : Finset V) {c,d}) (gap : ¬ G.Adj b d)
    (l : rk G ((P \ C) \ {c,d}) ≤ 2) (r : rk G ((P \ C) \ {a,b}) ≤ 2)
    (s : D ⊆ P) (hi : k+2 ≤ rk G D) : k-1 ≤ rk G (D ∩ C) := by
  have := cost G s (binary G e h sep gap l r)
  omega

theorem exactParts {i j : ℕ} (s : D ⊆ P) (high : i+j ≤ rk G D)
    (left : rk G C ≤ i) (right : rk G (P \ C) ≤ j) :
    rk G (D ∩ C) = i ∧ rk G (D \ C) = j := by
  have a := cost G s right
  have b := (rmono G (show D ∩ C ⊆ C from inter_subset_right)).trans left
  have c := (rmono G (sdiff_subset_sdiff s (Subset.refl C))).trans right
  have d := cost G (Subset.refl D) (le_refl (rk G (D \ C)))
  omega

theorem oneSide (high : 4 ≤ rk G Y) (low : rk G (Y \ {a,b}) ≤ 2) :
    a ∈ Y ∧ b ∈ Y ∧ rk G (Y \ {a,b}) = 2 ∧ rk G Y = 4 := by
  have ha : (Y.erase a).erase b ⊆ Y \ {a,b} := by
    intro v hv
    simp only [mem_erase,mem_sdiff,mem_insert,mem_singleton] at *
    tauto
  have hb : (Y.erase b).erase a ⊆ Y \ {a,b} := by
    intro v hv
    simp only [mem_erase,mem_sdiff,mem_insert,mem_singleton] at *
    tauto
  have x := upperOne G (Nat.lt_succ_of_le (rmono G ha))
  have y := upperOne G (Nat.lt_succ_of_le (rmono G hb))
  have z := upperOne G (Nat.lt_succ_of_le x)
  exact ⟨pin G (show rk G (Y.erase a) < 4 by omega) (Subset.refl Y) high,
    pin G (show rk G (Y.erase b) < 4 by omega) (Subset.refl Y) high, by omega, by omega⟩

#print axioms cost
#print axioms commonCost
#print axioms exactParts
#print axioms oneSide
end E628.Cuts80
