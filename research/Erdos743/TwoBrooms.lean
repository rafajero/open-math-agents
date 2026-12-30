/- Erdős 743 AD102. Rafael Jerônimo de Lima e Silva with OpenAI Codex.
   Selection, contacts and sign constraints. No graph packing claim. -/
namespace E743.TwoBrooms

theorem path_signs (u : Bool) :
    ∃ x y : Bool, x = u ∧ y ≠ u ∧ x ≠ y := by
  exact ⟨u, !u, rfl, by cases u <;> decide, by cases u <;> decide⟩

theorem connector_end (m r : Nat) (hr : 2 ≤ r) (hu : r ≤ 2*m-4) :
    (2*m-1+(r-1)) % (2*m) = r-2 ∧ r-2 < 2*m-2 := by
  rw [show 2*m-1+(r-1) = r-2+2*m by omega, Nat.add_mod_right,
    Nat.mod_eq_of_lt (by omega)]
  omega

theorem short_pair (m : Nat) (bad : List Nat) (room : bad.length < m-2) :
    ∃ e, 3 ≤ e ∧ e ≤ bad.length+3 ∧ e ≤ m ∧ e ∉ bad := by
  apply Classical.byContradiction
  intro hn
  have sub : List.range (bad.length+4) ⊆ [0,1,2] ++ bad := by
    intro e he
    have hl := List.mem_range.mp he
    rw [List.mem_append]
    by_cases h : e < 3
    · left
      simp
      omega
    · right
      exact Classical.byContradiction (fun hne =>
        hn ⟨e, by omega, by omega, by omega, hne⟩)
  have count := List.nodup_range.length_le_of_subset sub
  simp at count <;> omega

theorem pair_minimum (m j : Nat) (lo : 1 ≤ j) (hi : j ≤ m-2) :
    3 ≤ min (2*j+2) (2*m-2*j-1) ∧ min (2*j+2) (2*m-2*j-1) ≤ m ∧
      2*j+2 + (2*m-2*j-1) = 2*m+1 := by omega

theorem short_index (m e : Nat) (lo : 3 ≤ e) (hi : e ≤ m) :
    ∃ j, 1 ≤ j ∧ j ≤ m-2 ∧ min (2*j+2) (2*m-2*j-1) = e := by
  by_cases h : e%2 = 0
  · exact ⟨e/2-1, by omega, by omega, by omega⟩
  · exact ⟨(2*m-1-e)/2, by omega, by omega, by omega⟩

theorem fresh_position (m d e : Nat) (hd : d < m-2) (he : e ≤ d+3) :
    (m-2+(d+2)) % (2*m) = m+d ∧ e-1 < 2*(d+2) ∧
    2*(d+2) ≤ 2*m-2 := by
  rw [Nat.mod_eq_of_lt (by omega)]
  omega

theorem paid_lengths (m e : Nat) (k : Nat) (he : 3 ≤ e) (hu : e ≤ m)
    (hk : 1 ≤ k) (hl : k ≤ 2) :
    let h := e-k
    1 ≤ h ∧ h+k = e ∧ 2*m-1-h+(2-k) = 2*m+1-e := by omega

theorem reserves (m a d : Nat) (ha : a ≤ d) (hd : d ≤ m-2) (hm : 2 ≤ m) :
    a < m-1 ∧ m-1 < m+d ∧ m+d < 2*m-1 ∧
      (m+d = 2*m-2 ↔ d = m-2) := by omega

theorem two_payments (m d : Nat) (hd : d < m-2) :
    m-2 < m+d ∧ m+d < 2*m-2 ∧ 2*m-2 < 2*m-1 := by omega

theorem long_arm_sign (x z : Bool) :
    ∃ p y : Bool, p ≠ z ∧ y = x ∧ y ≠ (!x) := by
  exact ⟨!z, x, by cases z <;> decide, rfl, by cases x <;> decide⟩

theorem unit_tail (m r : Nat) (hr : r ≤ 2*m-4) (hm : 3 ≤ m) :
    r < 2*m-2 ∧ m-1 + (2*m-2) = (m-3)+2*m := by omega

theorem free_chain (k : Nat) (start : Bool) :
    ∃ f : Nat → Bool, f 0 = start ∧ ∀ i, i < k → f i ≠ f (i+1) := by
  refine ⟨fun i => if i%2 = 0 then start else !start, by simp, ?_⟩
  intro i _
  dsimp only
  split <;> split <;> first | omega | (cases start <;> decide)

end E743.TwoBrooms
