/- Erdős 743 AD103, Rafael Jerônimo de Lima e Silva with OpenAI Codex.
   Arithmetic of paired requests, boundary choices and overlap selection.
   Partial formalization. No claim of a graph packing theorem here. -/
namespace E743.OddRows

theorem row_sizes (m j : Nat) (lo : 1 ≤ j) (hi : j ≤ m-2) :
    4 ≤ 2*j+3 ∧ 4 ≤ 2*m-2*j ∧
    (2*j+3-2)+(2*m-2*j-2) = 2*m-1 := by omega

theorem row_partition (m e : Nat) (lo : 4 ≤ e) (hi : e ≤ 2*m-1) :
    ∃ j, 1 ≤ j ∧ j ≤ m-2 ∧ (e = 2*j+3 ∨ e = 2*m-2*j) := by
  by_cases he : e%2 = 1
  · exact ⟨(e-3)/2, by omega, by omega, Or.inl (by omega)⟩
  · exact ⟨(2*m-e)/2, by omega, by omega, Or.inr (by omega)⟩

theorem interior (m t : Nat) (lo : 1 ≤ t) (hi : t ≤ m-2) :
    0 < t ∧ t < m-1 ∧ m < m+t ∧ m+t < 2*m-1 := by omega

def boundary (m : Nat) (small mid large : Bool) : List Nat :=
  [2*m+1, if small then 2*m else m, if small then m else 2*m,
    if mid then (if large then m-1 else 2*m-1) else 0,
    if large then 2*m-1 else m-1]

theorem boundary_nodup (m : Nat) (hm : 2 ≤ m) (a b c : Bool) :
    (boundary m a b c).Nodup := by
  cases a <;> cases b <;> cases c <;> simp [boundary, List.nodup_cons] <;> omega

theorem boundary_free (m t : Nat) (lo : 1 ≤ t) (hi : t ≤ m-2) (a b c : Bool) :
    t ∉ boundary m a b c ∧ m+t ∉ boundary m a b c := by
  cases a <;> cases b <;> cases c <;> simp [boundary] <;> omega

theorem one_spoke (m : Nat) (hm : 2 ≤ m) :
    2*(m-2)+5+1 = 2*m+2 := by omega

theorem paired_counts (bb mixed pp : Nat) :
    let k := 2*bb+mixed
    let L := bb+mixed+pp
    k-L ≤ bb ∧ bb ≤ k/2 ∧ k-k/2 ≤ L ∧
      (mixed+2*pp ≤ L ↔ pp ≤ bb) := by omega

theorem canonical_shift (L k b i : Nat) (hk : k ≤ 2*L)
    (lb : k-L ≤ b) :
    let v := k-k/2
    let f := L+1-v
    b ≤ i → k/2 < f+i := by omega

theorem arm_budget (L k : Nat) (hk : k ≤ 2*L) :
    let h := k/2
    let v := k-h
    k+2+(L+1-h)+(L+1-v)+2 = 2*(L+2)+2 := by omega

def hits (f : Nat → Bool) : Nat → Nat
  | 0 => 0
  | i+1 => hits f i + (if f i then 1 else 0)

theorem hits_le (f : Nat → Bool) (i : Nat) : hits f i ≤ i := by
  induction i with
  | zero => simp [hits]
  | succ i ih => rw [hits]; split <;> omega

def overlap (f : Nat → Bool) (h j : Nat) := hits f h + (j - hits f j)

theorem overlap_step (f : Nat → Bool) (h j : Nat) :
    overlap f h (j+1) = overlap f h j + (if f j then 0 else 1) := by
  have hj := hits_le f j
  unfold overlap
  rw [hits]
  split <;> omega

theorem overlap_range (f : Nat → Bool) (h b : Nat) :
    (∃ j, j ≤ h ∧ overlap f h j = b) ↔ hits f h ≤ b ∧ b ≤ h := by
  have bound : ∀ i, ∀ j, j ≤ i → overlap f h j ≤ overlap f h i := by
    intro i
    induction i with
    | zero => intro j hj; simp [show j = 0 by omega]
    | succ i ih =>
      intro j hj
      by_cases e : j = i+1
      · rw [e]; exact Nat.le_refl _
      · have := ih j (by omega)
        rw [overlap_step]
        omega
  have endpt : overlap f h h = h := by
    have := hits_le f h
    unfold overlap
    omega
  constructor
  · rintro ⟨j, hj, rfl⟩
    exact ⟨by unfold overlap; omega, by have := bound h j hj; omega⟩
  · rintro ⟨lo, hi⟩
    suffices ∀ i, b ≤ overlap f h i → ∃ j, j ≤ i ∧ overlap f h j = b from
      this h (by omega)
    intro i
    induction i with
    | zero =>
      intro h0
      refine ⟨0, Nat.le_refl _, ?_⟩
      unfold overlap at *
      omega
    | succ i ih =>
      intro he
      by_cases hb : b ≤ overlap f h i
      · obtain ⟨j,hj,eq⟩ := ih hb
        exact ⟨j, by omega, eq⟩
      · refine ⟨i+1, Nat.le_refl _, ?_⟩
        rw [overlap_step] at he ⊢
        by_cases hf : f i = true <;> simp [hf] at he ⊢ <;> omega

end E743.OddRows
