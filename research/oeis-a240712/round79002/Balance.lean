import Std
namespace A240712.Round79002

/-- In a residual path a marked vertex has degree zero, one or two. -/
theorem mark_balance (u one two : Nat) :
    (u + one + two : Int) - (one + 2*two) = u-two := by omega

/-- A prime-hit mask on a homogeneous-free step-12 path has
at most ceil(length/2) hits. -/
def independent : List Bool → Prop
  | [] | [_] => True
  | a :: b :: xs => (a = false ∨ b = false) ∧ independent (b :: xs)
theorem path_hits (xs : List Bool) (h : independent xs) :
    xs.count true ≤ (xs.length+1)/2 := by
  match xs with
  | [] => decide
  | [a] => cases a <;> decide
  | a :: b :: xs =>
    have htail : independent xs := by
      cases xs with
      | nil => trivial
      | cons c cs => exact h.2.2
    have ih := path_hits xs htail
    have hab := h.1
    cases a <;> cases b <;> simp_all <;> omega

/-- Integer identity, with Q the unfilled capacity after reserving
the marked singleton components, and R removed prime hits. -/
theorem target_iff (C K M I U L R Q T : Int)
    (hits : K=L+R) (slack : C=L+U+Q) (marks : M-I=U-T) :
    (M-I ≥ C-K+1) ↔ R ≥ Q+T+1 := by omega
#print axioms mark_balance
#print axioms path_hits
#print axioms target_iff
end A240712.Round79002
