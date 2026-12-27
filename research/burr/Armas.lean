/- Rafael Jerônimo de Lima e Silva and Codex. Burr REC12.
   Conditional coloring of two disjoint tops. The geometric construction
   of the ranks and exit restrictions is not assumed to follow from Burr.
   The two towers motivating the statement are from Claude R115. -/
namespace BurrREC12

def avoid (i c : Nat) := if i < c then i else i+1

theorem skip (i c : Nat) : avoid i c ≠ c := by
  unfold avoid
  split <;> omega

theorem mono {i j : Nat} (c : Nat) (lt : i < j) : avoid i c < avoid j c := by
  unfold avoid
  split <;> split <;> omega

variable {Y B : Type} (f : B → Nat) (rank : Y → Nat) (exit : Y → Option B)

def tint (y : Y) : Nat :=
  match exit y with
  | none => rank y + 1
  | some z => avoid (rank y) (f z)

theorem reuse {a t : Nat}
    (A : Y → Y → Prop) (J : B → B → Prop) (link : Y → B → Prop)
    (source : ∀ x, rank x < t) (sink : ∀ z, f z < a)
    (strict : ∀ x y, A x y → rank y < rank x)
    (proper : ∀ z w, J z w → f z ≠ f w)
    (marked : ∀ x z, link x z → exit x = some z)
    (persist : ∀ x y z, A x y → exit x = some z → exit y = some z) :
    ∃ g : Sum Y B → Nat, (∀ s, g s < max a (t+1)) ∧
      (∀ x y, A x y → g (.inl x) ≠ g (.inl y)) ∧
      (∀ z w, J z w → g (.inr z) ≠ g (.inr w)) ∧
      (∀ x z, link x z → g (.inl x) ≠ g (.inr z)) := by
  refine ⟨Sum.elim (tint f rank exit) f, ?_, ?_, proper, ?_⟩
  · rintro (x|z)
    · change tint f rank exit x < _
      have h := source x
      unfold tint
      cases exit x <;> simp only [avoid] <;> first | omega | (split <;> omega)
    · exact Nat.lt_of_lt_of_le (sink z) (Nat.le_max_left _ _)
  · intro x y h
    change tint f rank exit x ≠ tint f rank exit y
    have lt := strict x y h
    unfold tint
    cases e : exit x with
    | none =>
      cases exit y <;> simp only [avoid] <;> first | omega | (split <;> omega)
    | some z =>
      rw [persist x y z h e]
      exact Ne.symm (Nat.ne_of_lt (mono (f z) lt))
  · intro x z h
    change tint f rank exit x ≠ f z
    unfold tint
    rw [marked x z h]
    exact skip _ _

theorem price (r t a b : Nat) (ha : 0 < a) :
    a+b+(r+t)+(r+t)+r+max a (t+1)+1 =
      2*(1+r+t+a+b)-2+(r+t+1)-b-min t (a-1) := by
  omega

theorem frontier (r t a b : Nat) (hr : 0 < r) (ht : r ≤ t) (ha : t ≤ a) (hb : a ≤ b)
    (fail : 2*(1+r+t+a+b)-2 ≤ a+b+(r+t)+(r+t)+r+max a (t+1)) :
    (r = t ∧ t = a ∧ a = b) ∨ (r+1 = t ∧ t = a ∧ a = b) ∨
      (r = t ∧ t = a ∧ a+1 = b) := by
  omega

end BurrREC12
