import Exceptional
namespace A240712.Round18

/-- A packing scans from left to right. Taking a true bit skips two more slots. -/
inductive Pack : List Bool → ℕ → Prop
 | nil : Pack [] 0
 | skip {b s k} : Pack s k → Pack (b::s) k
 | take {s k} : Pack (s.drop 2) k → Pack (true::s) (k+1)

def capacity : List Bool → ℕ
 | [] => 0
 | false::s => capacity s
 | true::s => capacity (s.drop 2)+1
termination_by s => s.length
decreasing_by all_goals simp <;> omega

private theorem slopes (s : List Bool) :
    capacity (s.drop 2) ≤ capacity (s.drop 1) ∧
    capacity (s.drop 1) ≤ capacity s ∧ capacity s ≤ capacity (s.drop 2)+1 := by
  induction s with
  | nil => simp [capacity]
  | cons b s ih =>
    cases b <;> simp only [List.drop_succ_cons,List.drop_zero,capacity] <;> omega

theorem optimal {s k} (h : Pack s k) : k ≤ capacity s := by
  induction h with
  | nil => simp [capacity]
  | @skip b s k hp ih => have hh := (slopes s).2.2; cases b <;> simp only [capacity] <;> omega
  | take hp ih => simp [capacity]; omega

theorem attained (s : List Bool) : Pack s (capacity s) := by
  cases s with
  | nil => simpa [capacity] using Pack.nil
  | cons b s =>
    cases b
    · simpa only [capacity] using Pack.skip (b:=false) (attained s)
    · simpa only [capacity] using Pack.take (attained (s.drop 2))
termination_by s.length
decreasing_by all_goals simp <;> omega
#print axioms optimal
#print axioms attained
end A240712.Round18
