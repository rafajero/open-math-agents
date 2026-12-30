/- Erdős 743 AD101. Rafael Jerônimo de Lima e Silva with OpenAI Codex.
   Contact selection and sign constraints. Partial formalization. -/
namespace E743.LongBroom

def row (m s t : Nat) : Prop := 1 ≤ t ∧ t < m ∧ t ≠ s

def left (m s t : Nat) (swap : Bool) : Nat :=
  if t < s then t-1 else if swap ∧ t = s+1 then m+s else t

def right (m a t : Nat) : Nat :=
  if t ≤ a then m+t-1 else m+t

theorem left_injective (m s t u : Nat) (swap : Bool)
    (ht : row m s t) (hu : row m s u)
    (eq : left m s t swap = left m s u swap) : t = u := by
  unfold row at *
  unfold left at eq
  split at eq <;> split at eq <;> repeat first | omega | split at eq

theorem right_injective (m s a t u : Nat)
    (ht : row m s t) (hu : row m s u)
    (eq : right m a t = right m a u) : t = u := by
  unfold row at *
  unfold right at eq
  split at eq <;> split at eq <;> omega

theorem left_range (m s w : Nat) (swap : Bool)
    (lo : 1 ≤ s) (hi : s < m) (room : swap → s+1 < m) :
    (∃ t, row m s t ∧ left m s t swap = w) ↔
    w < s-1 ∨ (s < w ∧ w < m ∧ (swap → w ≠ s+1)) ∨ (swap ∧ w = m+s) := by
  constructor
  · rintro ⟨t, ht, he⟩
    unfold row at ht
    unfold left at he
    split at he
    · exact Or.inl (by omega)
    · split at he
      · exact Or.inr (Or.inr ⟨by rename_i q; exact q.1, by omega⟩)
      · right; left
        exact ⟨by omega, by omega, by intro h; simp_all⟩
  · rintro (h | ⟨h,k,p⟩ | ⟨h,k⟩)
    · refine ⟨w+1, by unfold row; omega, ?_⟩
      simp [left, show w+1 < s by omega]
    · refine ⟨w, by unfold row; omega, ?_⟩
      simp [left, show ¬w < s by omega, show ¬(swap = true ∧ w = s+1) from
        fun q => (p q.1) q.2]
    · specialize room h
      refine ⟨s+1, by unfold row; omega, ?_⟩
      simp [left, h, k, show ¬ s+1 < s by omega]

theorem right_range (m s a w : Nat) (lo : a < s) (hi : s < m) :
    (∃ t, row m s t ∧ right m a t = w) ↔
    m ≤ w ∧ w < 2*m ∧ w ≠ m+a ∧ w ≠ m+s := by
  constructor
  · rintro ⟨t, ht, he⟩
    unfold row at ht
    unfold right at he
    split at he <;> omega
  · intro h
    by_cases hh : w < m+a
    · refine ⟨w+1-m, by unfold row; omega, ?_⟩
      unfold right
      split <;> omega
    · refine ⟨w-m, by unfold row; omega, ?_⟩
      unfold right
      split <;> omega

theorem free_contacts (m s a w : Nat) (swap : Bool) (lo : a < s)
    (hi : s < m) (room : swap → s+1 < m) (hw : w < 2*m) :
    (w ≠ s-1 ∧ ¬(∃ t, row m s t ∧ left m s t swap = w) ∧
        ¬(∃ t, row m s t ∧ right m a t = w)) ↔
      w = s ∨ w = m+a ∨ w = (if swap then s+1 else m+s) := by
  rw [left_range m s w swap (by omega) hi room, right_range m s a w lo hi]
  cases swap <;> simp_all <;> omega

theorem no_overlap (m s a t u : Nat) (swap : Bool) (lo : a < s)
    (ht : row m s t) (hu : row m s u) : left m s t swap ≠ right m a u := by
  unfold row at *
  unfold left right
  split <;> split <;> repeat first | omega | split

theorem detour_position (m s h : Nat) (hs : s+1 < m) (hh : h ≤ 2*m-3) :
    (s+1+(m-1)) % (2*m) = m+s ∧ h < 2*(m-1) := by
  rw [Nat.mod_eq_of_lt (by omega)]
  omega

theorem detour_room (m s r : Nat) (hr : 2 ≤ r) (he : s+r ≤ m) :
    s+1 < m ∧ s+r-1 ≤ m-1 ∧ m+s < 2*m-1 := by omega

def signAfter (k : Nat) (x : Bool) : Bool := if k % 2 = 0 then x else !x

theorem sign_chain (f : Nat → Bool) (s k : Nat)
    (h : ∀ i, i < k → f (s+i+1) = !f (s+i)) :
    f (s+k) = signAfter k (f s) := by
  induction k with
  | zero => simp [signAfter]
  | succ k ih =>
    rw [← Nat.add_assoc, h k (by omega), ih (fun i hi => h i (by omega))]
    unfold signAfter
    split <;> split <;> first | omega | simp

theorem connector_parity (f : Nat → Bool) (s r : Nat) (hr : 0 < r)
    (h : ∀ i, i < r-1 → f (s+i+1) = !f (s+i)) :
    f (s+(r-1)) = f s ↔ r % 2 = 1 := by
  rw [sign_chain f s (r-1) h]
  unfold signAfter
  split
  · simp; omega
  · cases f s <;> simp <;> omega

/-- After replacing just the first obligation, the connector may close
    with either prescribed external colour and any positive chain length. -/
theorem redirected (k : Nat) (hk : 0 < k) (zColor : Bool) :
    ∃ f : Nat → Bool, f 0 = (!zColor) ∧ f k = f 0 ∧
      ∀ i, 0 < i → i < k → f i = !(f (i+1)) := by
  let f := fun i : Nat => if i = 0 then !zColor else signAfter (k-i) (!zColor)
  refine ⟨f, by simp [f], by simp [f, signAfter, show k ≠ 0 by omega], ?_⟩
  intro i hi hu
  simp only [f, if_neg (show i ≠ 0 by omega), if_neg (show i+1 ≠ 0 by omega)]
  unfold signAfter
  split <;> split <;> first | omega | simp

end E743.LongBroom
