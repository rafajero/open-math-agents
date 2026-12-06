import Residual
namespace A240712.Round26

-- Relabel event vertices in parent-before-child order. A root points to itself.
def credited (parent : Nat → Nat) (row : List Nat) (j : Nat) : Bool :=
  decide (parent j < j) && row.contains (parent j)

def charge (parent : Nat → Nat) (row : List Nat) : Nat :=
  (row.filter (fun j => !(credited parent row j))).length

private theorem root {parent : Nat → Nat} {row : List Nat} {i : Nat}
    (hi : i∈row) : ∃ j∈row, credited parent row j=false := by
  induction i using Nat.strongRecOn with
  | ind i ih =>
    cases h : credited parent row i with
    | false => exact ⟨i,hi,h⟩
    | true =>
      simp [credited] at h
      exact ih (parent i) h.1 h.2

theorem positive_charge (parent : Nat → Nat) (i : Nat) (is : List Nat) :
    0 < charge parent (i::is) := by
  obtain ⟨j,hj,h⟩ := root (parent:=parent) (row:=i::is) (i:=i) (by simp)
  have mem : j ∈ (i::is).filter (fun t => !(credited parent (i::is) t)) :=
    List.mem_filter.mpr ⟨hj,by simp [h]⟩
  unfold charge
  exact List.length_pos_of_mem mem

private theorem partition_count (f : Nat → Bool) (l : List Nat) :
    (l.filter f).length + (l.filter (fun i => !(f i))).length = l.length := by
  induction l with
  | nil => rfl
  | cons a as ih => cases h : f a <;> simp [h] <;> omega

theorem charge_identity (parent : Nat → Nat) (row : List Nat) :
    (row.filter (credited parent row)).length + charge parent row = row.length :=
  partition_count _ _

def debit (parent : Nat → Nat) (rows : List (List Nat)) :=
  (rows.map (charge parent)).sum

theorem no_survivor (parent : Nat → Nat) (rows : List (List Nat)) (bad : [] ∉ rows) :
    rows.length ≤ debit parent rows := by
  induction rows with
  | nil => exact Nat.le_refl 0
  | cons r rs ih =>
    have tail := ih (fun h => bad (by simp [h]))
    cases r with
    | nil => exact False.elim (bad (by simp))
    | cons i is =>
      have pos := positive_charge parent i is
      simp [debit] at tail ⊢
      omega

theorem forest_survivor (parent : Nat → Nat) (rows : List (List Nat))
    (gain : debit parent rows < rows.length) : [] ∈ rows := by
  by_cases h : [] ∈ rows
  · exact h
  · have := no_survivor parent rows h; omega

-- Charge the pivot prime exactly and run the forest on rows without that prime.
theorem split_survivor (parent : Nat → Nat) (rows : List (List Nat)) (pivot : Nat)
    (gain : let rest := rows.filter (fun r => !(r.contains pivot))
            debit parent rest < rest.length) : [] ∈ rows :=
  (List.mem_filter.mp (forest_survivor _ _ gain)).1

#print axioms positive_charge
#print axioms charge_identity
#print axioms no_survivor
#print axioms forest_survivor
#print axioms split_survivor
end A240712.Round26
