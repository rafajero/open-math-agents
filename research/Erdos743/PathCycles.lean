/-!
# Contact colours for paths and pairs of brooms (Erdős 743, AD98)

Rafael Jerônimo de Lima e Silva with OpenAI Codex.
The two centres have labels false and true. The switch of two secondary
contacts occurs only for m odd and small-side weight m - 2.
These results cover the contact constraints, separately from embedding
the Walecki paths. No unrestricted packing theorem is asserted.
-/

namespace E743.PathCycles

/-- Switching the two boundary contacts is an involution. -/
def redirect (m y : Nat) : Nat :=
  if y = m - 2 then m - 1 else if y = m - 1 then m - 2 else y

theorem redirect_twice (m y : Nat) (hm : 2 ≤ m) :
    redirect m (redirect m y) = y := by
  unfold redirect
  repeat' first | split | omega

theorem redirect_in_range (m y : Nat) (hm : 2 ≤ m) :
    redirect m y < 2*m ↔ y < 2*m := by
  unfold redirect
  repeat' first | split | omega

/-- The colour of a contact is opposite to that of the hub it uses. -/
def shade (k y : Nat) : Bool := decide (y < 2*k)

/-- Away from the special exchange every consecutive pair is monochromatic. -/
theorem plain_pair (k t : Nat) :
    shade k (2*t) = decide (t < k) ∧ shade k (2*t+1) = decide (t < k) := by
  simp only [shade, decide_eq_decide]
  omega

/-- Active ports of the ordinary L and H cuts. -/
theorem ordinary_ports (m k : Nat) :
    (∀ t : Nat, 0 < t → t < k → shade k (t-1) = true) ∧
    (∀ t : Nat, k ≤ t → t+1 < m → shade k (t+m-1) = false) := by
  simp only [shade, decide_eq_true_eq, decide_eq_false_iff_not]
  constructor <;> intro t _ _ <;> omega

/-- The terminal condition at the last row and the two movable marks of row zero. -/
theorem border_ports (m k : Nat) (D : Nat → Prop) (hk : 0 < k) (hu : k < m)
    (h₀ : D (2*m-1) ∨ m ≤ 2*k) (h₁ : D (m-2) ∨ 2*k ≤ m-2) :
    (D (2*m-1) ∨ shade k (2*m-1) ≠ shade k (m-1)) ∧
    (D (m-2) ∨ shade k (m-2) = shade k (2*m-2)) := by
  simp only [shade, ne_eq, decide_eq_decide]
  constructor
  · rcases h₀ with h | h
    · exact Or.inl h
    · right
      omega
  · rcases h₁ with h | h
    · exact Or.inl h
    · right
      omega

/-- In the exceptional odd case the primary contacts stay in place.
The secondaries move to the correct side of each cut. -/
theorem exchange_geometry (k t : Nat) (hk : 0 < k) :
    (t < k → redirect (2*k+1) (2*t) = 2*t ∧
      2*t < redirect (2*k+1) (2*t+1) ∧ redirect (2*k+1) (2*t+1) ≤ 2*k) ∧
    (k ≤ t → redirect (2*k+1) (2*t+1) = 2*t+1 ∧
      redirect (2*k+1) (2*t) ≤ 2*t) := by
  unfold redirect
  repeat' first | split | omega

/-- On the odd exceptional palette the selected contacts are still paired. -/
theorem exchange_colours (k t : Nat) (hk : 0 < k) :
    let r := redirect (2*k+1)
    let s := fun y => shade k (r y)
    s (r (2*t)) = decide (t < k) ∧ s (r (2*t+1)) = decide (t < k) := by
  dsimp only
  rw [redirect_twice _ _ (by omega), redirect_twice _ _ (by omega)]
  exact plain_pair k t

theorem exchange_ports (k : Nat) (hk : 0 < k) :
    let s := fun y => shade k (redirect (2*k+1) y)
    (∀ t : Nat, 0 < t → t < k → s (t-1) = true) ∧
    (∀ t : Nat, k ≤ t → t < 2*k → s (t+2*k) = false) ∧
    s (2*k-1) = false ∧ s (2*k) = true := by
  dsimp only
  simp only [shade, decide_eq_true_eq, decide_eq_false_iff_not]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro t _ _
    unfold redirect
    repeat' first | split | omega
  · intro t _ _
    unfold redirect
    repeat' first | split | omega
  · unfold redirect
    repeat' first | split | omega
  · unfold redirect
    repeat' first | split | omega

/-- A sufficient condition for both sides of an interior broom row. -/
def CanBranch (m t : Nat) (s : Nat → Bool) (D : Nat → Prop) : Prop :=
  (D (t-1) ∨ s (t-1) = s (2*t)) ∧
  (D (t+m-1) ∨ s (t+m-1) = s (2*t+1))

theorem free_tail (m k t : Nat) (D : Nat → Prop) (hm : k < m) (ht : 2*k < t) :
    CanBranch m t (shade k) D := by
  constructor <;> right <;> simp only [shade, decide_eq_decide] <;> omega

theorem all_rows_two_units (m t : Nat) (D : Nat → Prop)
    (h₀ : D 0) (h₁ : D 1) (ht : 1 ≤ t) (hu : t+1 < m) :
    CanBranch m t (shade 1) D := by
  constructor
  · by_cases h : t-1 < 2
    · left
      rcases (show t-1 = 0 ∨ t-1 = 1 by omega) with e | e
      · rwa [e]
      · rwa [e]
    · right
      simp only [shade, decide_eq_decide]
      omega
  · right
    simp only [shade, decide_eq_decide]
    omega

end E743.PathCycles
