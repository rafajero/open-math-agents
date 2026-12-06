import Profiles
namespace A240712.Round21
open Round19
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def rev (v : Nat) := 8*(v%2)+4*(v/2%2)+2*(v/4%2)+v/8%2
-- Encoded label is the score plus 32 for a local win.

def table : Array Nat := #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 2, 1, 2, 2, 3, 0, 1, 1, 2, 1, 2, 2, 3, 0, 1, 1, 2, 1, 2, 2, 3, 1, 2, 2, 3, 2, 3, 3, 4, 0, 2, 2, 36, 2, 36, 36, 38, 1, 3, 35, 37, 3, 37, 37, 39, 0, 1, 1, 2, 1, 2, 2, 3, 1, 2, 2, 3, 2, 3, 3, 4, 0, 2, 2, 36, 2, 36, 36, 38, 1, 3, 3, 37, 35, 37, 37, 39, 0, 2, 2, 36, 2, 36, 36, 38, 2, 4, 36, 38, 36, 38, 38, 40, 0, 3, 3, 38, 3, 38, 38, 41, 2, 5, 37, 40, 37, 40, 40, 43, 0, 0, 1, 1, 1, 1, 2, 2, 1, 1, 2, 2, 2, 2, 3, 3, 0, 1, 2, 3, 2, 3, 4, 5, 1, 2, 3, 4, 3, 4, 5, 6, 0, 1, 2, 35, 2, 3, 36, 37, 2, 3, 36, 37, 36, 37, 38, 39, 0, 2, 3, 37, 3, 37, 38, 40, 2, 4, 37, 39, 37, 39, 40, 42, 0, 1, 2, 3, 2, 35, 36, 37, 2, 3, 36, 37, 36, 37, 38, 39, 0, 2, 3, 37, 3, 37, 38, 40, 2, 4, 37, 39, 37, 39, 40, 42, 0, 2, 3, 37, 3, 37, 38, 40, 3, 5, 38, 40, 38, 40, 41, 43, 0, 3, 4, 39, 4, 39, 40, 43, 3, 6, 39, 42, 39, 42, 43, 46]
def potential : Array Nat := #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 4, 0, 0, 0]
def tag (u v : Nat) := table[u+16*v]!
def source (u v : Nat) := u%8+8*(v%8)
def dest (u v : Nat) := u/2+8*(v/2)
theorem faithful : ∀ u v : Fin 16, tag u v =
    (profile u (rev v)).sum + (if center u (rev v) || mixed u (rev v) then 32 else 0) := by decide +kernel
theorem small_score : ∀ u v : Fin 16, (profile u (rev v)).sum < 32 := by decide +kernel
def forced (l m r : Nat) : Bool :=
  (l==0 && m==2 && r==4) || (l==4 && m==2 && r==0) ||
  (l>=5 && r>=6) || (l>=6 && r>=5) || (l>=5 && m>=4 && r>=5)
def incoming : Array (List Nat) := #[[0, 1], [0, 1, 2], [0, 1, 2], [0, 2, 3], [0, 1], [0, 1, 2], [0, 1, 2], [0, 2, 3], [0, 1, 2], [1, 2], [1, 2], [2, 3], [1, 2, 3], [2, 3], [2, 3], [3, 4], [0, 1, 2], [1, 2], [1, 2], [2, 3], [1, 2, 3], [2, 3], [2, 3], [3, 4], [0, 2, 3], [2, 3], [2, 3], [], [2, 4, 5], [], [], [], [0, 1], [1, 2, 3], [1, 2, 3], [2, 4, 5], [1, 2], [2, 3, 4], [2, 3, 4], [3, 5, 6], [0, 1, 2], [2, 3], [2, 3], [], [2, 3, 4], [], [], [], [0, 1, 2], [2, 3], [2, 3], [], [2, 3, 4], [], [], [], [0, 2, 3], [3, 4], [3, 4], [], [3, 5, 6], [], [], []]
theorem incoming_ok : ∀ u v : Fin 16, tag u v < 32 → tag u v ∈ incoming[dest u v]! := by decide +kernel
def outgoing : Array (List Nat) := #[[0, 1], [0, 1], [0, 1, 2], [0, 1, 2], [0, 1, 2], [0, 1, 2], [0, 2, 3], [0, 2, 3], [0, 1], [1, 2], [1, 2, 3], [2, 3, 4], [1, 2, 3], [2, 3, 4], [2, 4, 5], [3, 5, 6], [0, 1, 2], [1, 2, 3], [1, 2], [2, 3], [1, 2], [2, 3], [2, 3], [3, 4], [0, 1, 2], [2, 3, 4], [2, 3], [], [2, 3], [], [], [], [0, 1, 2], [1, 2, 3], [1, 2], [2, 3], [1, 2], [2, 3], [2, 3], [3, 4], [0, 1, 2], [2, 3, 4], [2, 3], [], [2, 3], [], [], [], [0, 2, 3], [2, 4, 5], [2, 3], [], [2, 3], [], [], [], [0, 2, 3], [3, 5, 6], [3, 4], [], [3, 4], [], [], []]
theorem outgoing_ok : ∀ u v : Fin 16, tag u v < 32 → tag u v ∈ outgoing[source u v]! := by decide +kernel
theorem middle_ok : ∀ u v : Fin 16, tag u v < 32 →
    (incoming[source u v]!).all (fun l => (outgoing[dest u v]!).all
      (fun r => !forced l (tag u v) r)) = true := by decide +kernel
/-- The right and left three-bit overlaps agree at both boundaries. -/
theorem triple (a b c d e f : Fin 16)
    (h₁ : dest a b = source c d) (h₂ : dest c d = source e f)
    (win : forced (tag a b %32) (tag c d %32) (tag e f %32) = true) :
    32≤tag a b ∨ 32≤tag c d ∨ 32≤tag e f := by
  by_cases ha : 32 ≤ tag a b
  · exact Or.inl ha
  by_cases hc : 32 ≤ tag c d
  · exact Or.inr (Or.inl hc)
  by_cases he : 32 ≤ tag e f
  · exact Or.inr (Or.inr he)
  have fail : tag a b < 32 ∧ tag c d < 32 ∧ tag e f < 32 := by omega
  have left := incoming_ok a b fail.1
  have right := outgoing_ok e f fail.2.2
  rw [h₁] at left
  rw [←h₂] at right
  have m := middle_ok c d fail.2.1
  have g := List.all_eq_true.mp (List.all_eq_true.mp m _ left) _ right
  rw [Nat.mod_eq_of_lt fail.1, Nat.mod_eq_of_lt fail.2.1, Nat.mod_eq_of_lt fail.2.2] at win
  simp [win] at g
theorem win_goal {P : Nat → Prop} {x y : Nat} (u v : Fin 16) (s : x+18≤y)
    (a : ∀ i, hit u i=true → P (x+6*i)) (b : ∀ j, hit (rev v) j=true → P (y+6*j))
    (h : 32≤tag u v) : Goal P (x+y+18) := by
  rw [faithful] at h
  have hsmall := small_score u v
  cases e : (center u (rev v) || mixed u (rev v)) with
  | false => simp [e] at h; omega
  | true =>
    rcases Bool.or_eq_true_iff.mp e with c|m
    · exact center_goal s a b c
    · exact mixed_goal s a b m
theorem edge_bound : ∀ u v : Fin 16, tag u v < 32 →
    3*tag u v + potential[source u v]! ≤ 14 + potential[dest u v]! := by decide +kernel
theorem pot_bound : ∀ j : Fin 64, potential[j.val]! ≤ 4 := by decide +kernel
inductive Walk : Nat → Nat → Nat → Nat → Prop where
  | empty (j : Fin 64) : Walk j j 0 0
  | append {s L W : Nat} (u v : Fin 16) (h : tag u v < 32)
      (prev : Walk s (source u v) L W) : Walk s (dest u v) (L+1) (W+tag u v)
theorem telescope {s t L W} (h : Walk s t L W) :
    3*W+potential[s]! ≤ 14*L+potential[t]! := by
  induction h with
  | empty => simp
  | append u v h _ ih =>
    have e := edge_bound u v h
    omega
theorem finite_bound {s L W} (t : Fin 64) (h : Walk s t L W) : 3*W ≤ 14*L+4 := by
  have e := telescope h
  have b := pot_bound t
  omega
theorem closed_bound {s L W} (h : Walk s s L W) : 3*W ≤ 14*L := by
  have e := telescope h
  omega
theorem sharp_cycle : Walk 58 58 3 14 := by
  apply Walk.append (u := 4) (v := 15) (by decide)
  apply Walk.append (u := 9) (v := 15) (by decide)
  apply Walk.append (u := 2) (v := 15) (by decide)
  exact Walk.empty 58
#print axioms faithful
#print axioms small_score

#print axioms triple
#print axioms win_goal
#print axioms edge_bound
#print axioms finite_bound
#print axioms closed_bound
#print axioms sharp_cycle
end A240712.Round21
