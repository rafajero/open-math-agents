import Many80
namespace E628.Cuts80
open Finset
variable {I Z : Type} [DecidableEq I] [DecidableEq Z]

def load (J : Finset I) (F : I → Finset Z) (z : Z) := (J.filter fun i => z ∈ F i).card

omit [DecidableEq I] in
theorem rowSum (J : Finset I) (F : I → Finset Z) (i : I) :
    ∑ z ∈ F i, load J F z = ∑ j ∈ J, (F i ∩ F j).card := by
  unfold load
  simp only [card_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  rw [← card_filter]
  congr 1

theorem degreeFormula (J M : Finset I) (F : I → Finset Z) (i : I)
    (sub : M ⊆ J) (hi : i ∈ M) (row : (F i).card = 4)
    (near : ∀ j ∈ M, j ≠ i → (F i ∩ F j).card = 3)
    (far : ∀ j ∈ J, j ∉ M → (F i ∩ F j).card = 1) :
    ∑ z ∈ F i, load J F z = J.card + 2*M.card + 1 := by
  rw [rowSum,← sum_sdiff sub,← add_sum_erase _ _ hi]
  have a : ∑ j ∈ J \ M, (F i ∩ F j).card = (J \ M).card * 1 := by
    rw [← smul_eq_mul,← sum_const]
    exact sum_congr rfl fun j h => far j (mem_sdiff.mp h).1 (mem_sdiff.mp h).2
  have b : ∑ j ∈ M.erase i, (F i ∩ F j).card = (M.erase i).card * 3 := by
    rw [← smul_eq_mul,← sum_const]
    exact sum_congr rfl fun j h => near j (mem_erase.mp h).2 (mem_erase.mp h).1
  rw [a,b,card_sdiff_of_subset sub,card_erase_of_mem hi,inter_self,row]
  have := card_le_card sub
  have := card_pos.mpr (show M.Nonempty from ⟨i,hi⟩)
  omega

omit [DecidableEq I] in
theorem equalSwap (J : Finset I) (F : I → Finset Z) (i j : I) (a b : Z)
    (eq : ∑ z ∈ F i, load J F z = ∑ z ∈ F j, load J F z)
    (u : a ∈ F i) (v : b ∈ F j) (w : (F i).erase a = (F j).erase b) :
    load J F a = load J F b := by
  rw [← add_sum_erase _ _ u,← add_sum_erase _ _ v,w] at eq
  exact Nat.add_right_cancel eq

theorem sameOutside (A B T : Finset Z) (a b : Z) (u : a ∈ A) (v : b ∈ B)
    (same : A.erase a = B.erase b) (eq : (A ∩ T).card = (B ∩ T).card) :
    a ∈ T ↔ b ∈ T := by
  have e : (A ∩ T).erase a = (B ∩ T).erase b := by
    rw [← erase_inter,← erase_inter,same]
  have r := congrArg Finset.card e
  have aux : ∀ (S : Finset Z) (x : Z), x ∈ S →
      ((S ∩ T).erase x).card + (if x ∈ T then 1 else 0) = (S ∩ T).card := by
    intro S x hx
    by_cases h : x ∈ T
    · have y := mem_inter.mpr ⟨hx,h⟩
      rw [if_pos h,card_erase_add_one y]
    · rw [if_neg h,erase_eq_of_notMem (fun z => h (mem_inter.mp z).2),add_zero]
  have l := aux A a u
  have k := aux B b v
  split_ifs at l k <;> first | omega | tauto

/-- A non-special row contains all three petals and one ordinary column
of the special pair. The latter has degree three when n = 9. -/
theorem noPetals (n m q t l : ℕ) (lo : 9 ≤ n) (hi : n ≤ 10)
    (size : q ≤ m+1) (deg : q = 3 ∨ q = 4)
    (wt : t+11 = n+2*m) (last : l ≤ 1) (pair : n = 9 → l = 0)
    (three : t = 3*(q-3)+l) : False := by
  omega

/-- At order eleven a pair outside the special column would swap two
degree-four columns. Their remaining three occurrences form a clique
of rows in a block of size at most two. -/
theorem noOuterPair (m q t : ℕ) (wt : t+11 = 11+2*2)
    (full : t = 4 → q = 4) (host : q ≤ m+1) (cap : 11+2*m ≤ 16) : False := by
  omega

#print axioms rowSum
#print axioms degreeFormula
#print axioms equalSwap
#print axioms sameOutside
#print axioms noPetals
#print axioms noOuterPair
end E628.Cuts80
