import Flanks
namespace A240712.Round32
/-- End primality flags l,r; middle primality m; previously certified double loss k. -/
def weight (l m r k : Bool) : Int :=
  1 - (if l then 0 else 1) - (if r then 0 else 1) + (if k || m then 1 else 0)
def Two (l m r : Bool) := (l && m) || (l && r) || (m && r)

theorem positive_row (l m r k : Bool) (valid : k=true → l=false ∧ r=false) :
    0 < weight l m r k ↔ Two l m r=true := by
  cases l <;> cases m <;> cases r <;> cases k <;> simp_all [weight,Two]

theorem first_cross {old : Int} (l m r k : Bool) (valid : k=true → l=false ∧ r=false)
    (before : old≤0) (after : 0<old+weight l m r k) : Two l m r=true :=
  (positive_row l m r k valid).mp (by omega)

theorem nonpositive_total (xs : List Int) (h : ∀ v ∈ xs, v≤0) : xs.sum ≤ 0 := by
  induction xs with
  | nil => decide
  | cons x xs ih =>
    have a := h x (by simp)
    have b := ih (fun v mem => h v (List.mem_cons_of_mem _ mem))
    simp only [List.sum_cons];omega

#print axioms positive_row
#print axioms first_cross
#print axioms nonpositive_total
end A240712.Round32
