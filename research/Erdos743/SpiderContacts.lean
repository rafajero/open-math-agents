import Mathlib.Init

/-!
# Freeing a single broom from its partner

AD95.L5. Rafael Jerônimo de Lima e Silva with OpenAI Codex.
These are the slot computations for the general four donor pattern.
The path realizations and exceptional tables are separate.
-/

namespace E743.SpiderContacts

def f (i : Int) : Int := if i % 2 = 0 then i / 2 else -1 - i / 2

def b (i : Int) : Int := if i % 2 = 0 then i / 2 - 1 else -(i + 1) / 2

/-- The contact is fixed at -1 on the original row. -/
theorem sharedContact (k h : Int) :
    b h + f (k-1) = b h - b k - 1 := by
  unfold b f
  split <;> split <;> split <;> omega

/-- On row 7 starting at -2 the free contact comes after the short trunk. -/
theorem spareContact (m k t : Int) (hm : 9 ≤ m) (h : 3 ≤ k) (hk : k ≤ m)
    (avoid : k ≠ 3 ∧ k ≠ 5 ∧ k ≠ 7)
    (ht : t = b k + f k ∨ t = b k + f (k-2)) :
    ∃ v : Int, 5 < v ∧ v < 2*m ∧ (-2 + f v = t ∨ -2 + f v = t-2*m) := by
  have rangeT : (2 ≤ t ∧ t ≤ m-1) ∨ (-m-1 ≤ t ∧ t ≤ -9) := by
    unfold b f at ht
    split at ht <;> split at ht <;> omega
  rcases rangeT with a | a
  · by_cases he : t+2 < m
    · refine ⟨2*(t+2), by omega, by omega, Or.inl ?_⟩
      unfold f
      split <;> omega
    · refine ⟨2*(2*m-t-2)-1, by omega, by omega, Or.inr ?_⟩
      unfold f
      split <;> omega
  · refine ⟨2*(-t-2)-1, by omega, by omega, Or.inl ?_⟩
    unfold f
    split <;> omega

/-- The spare contact moves to the donors and -1 moves to the selected path. -/
theorem contactPerm (t : Int) :
    List.Perm [-1,-4,-3,-2,-7,-6,-8,-5,t] [-1,-2,-3,-4,-5,-6,-7,-8,t] := by
  apply List.Perm.cons
  apply List.perm_cons_append_cons (l₁ := [-2, -3]) (l₂ := [-5, -6, -7, -8, t]) (-4)
  apply List.perm_cons_append_cons (l₁ := [-2]) (l₂ := [-5, -6, -7, -8, t]) (-3)
  apply List.Perm.cons
  apply List.perm_cons_append_cons (l₁ := [-5, -6]) (l₂ := [-8, t]) (-7)
  apply List.perm_cons_append_cons (l₁ := [-5]) (l₂ := [-8, t]) (-6)
  apply List.perm_cons_append_cons (l₁ := [-5]) (l₂ := [t]) (-8)
  apply List.Perm.cons
  apply List.Perm.cons
  exact List.Perm.nil

end E743.SpiderContacts
