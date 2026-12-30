/- Rafael Jerônimo de Lima e Silva with OpenAI Codex. Erdős 743, AD100.
   Arithmetic and colour sublemmas only. No graph packing claim. -/
namespace E743.HybridRows

def pay (a t : Nat) : Nat := if t ≤ a then t - 1 else t

theorem pay_strict (a i j : Nat) (hi : 1 ≤ i) (h : i < j) :
    pay a i < pay a j := by
  unfold pay
  split <;> split <;> omega

theorem pay_range (M a z : Nat) (ha : a ≤ M) :
    (∃ t, 1 ≤ t ∧ t ≤ M ∧ pay a t = z) ↔ z ≤ M ∧ z ≠ a := by
  constructor
  · rintro ⟨t, ht, hu, hz⟩
    unfold pay at hz
    split at hz <;> omega
  · rintro ⟨hz, hn⟩
    by_cases h : z < a
    · refine ⟨z+1, by omega, by omega, ?_⟩
      unfold pay
      split <;> omega
    · refine ⟨z, by omega, by omega, ?_⟩
      unfold pay
      split <;> omega

def spent (m a d z : Nat) : Prop :=
  z = 2*m-1 ∨ (∃ t, 1 ≤ t ∧ t ≤ m-2 ∧ pay a t = z) ∨
    (∃ t, 1 ≤ t ∧ t ≤ m-2 ∧ pay d t = z-m) ∧ m ≤ z

theorem three_left (m a d z : Nat) (hm : 2 ≤ m) (ha : a ≤ d)
    (hd : d ≤ m-2) (hz : z < 2*m) :
    ¬ spent m a d z ↔ z = a ∨ z = m-1 ∨ z = m+d := by
  unfold spent
  rw [pay_range _ a _ (by omega), pay_range _ d _ hd]
  omega

theorem distinct_left (m a d : Nat) (hm : 2 ≤ m) (ha : a ≤ d)
    (hd : d ≤ m-2) : a < m-1 ∧ m-1 < m+d ∧ m+d < 2*m-1 := by omega

def cut (m j : Nat) (rev : Bool) : Nat :=
  if rev then 2*m-2*j-2 else 2*j+1

theorem cut_lengths (m j : Nat) (rev : Bool) (lo : 1 ≤ j) (hi : j ≤ m-2) :
    let h := cut m j rev
    2 ≤ h ∧ 2 ≤ 2*m-1-h ∧
    (h+1,2*m-1-h+1) =
      (if rev then (2*m-2*j-1,2*j+2) else (2*j+2,2*m-2*j-1)) := by
  cases rev <;> simp [cut] <;> omega

theorem even_index (m z : Nat) (lo : 3 ≤ z) (hi : z ≤ 2*m-2)
    (even : z % 2 = 0) : 1 ≤ z/2-1 ∧ z/2-1 ≤ m-2 ∧ 2*(z/2-1)+2 = z := by omega

theorem odd_index (m z : Nat) (lo : 3 ≤ z) (hi : z ≤ 2*m-2)
    (odd : z % 2 = 1) :
    let j := (2*m-1-z)/2
    1 ≤ j ∧ j ≤ m-2 ∧ 2*m-2*j-1 = z := by omega

theorem opposite_contact (x y : Bool) (h : x ≠ y) : (!y) = x := by
  cases x <;> cases y <;> simp_all

theorem same_hub_pair (x y z : Bool) : x = y ∨ x = z ∨ y = z := by
  cases x <;> cases y <;> cases z <;> decide

theorem colour_chain (fixed seed : Nat → Bool) (u : Nat) :
    ∃ f : Nat → Bool, f u = seed u ∧ ∀ i, i < u →
      f i = if fixed i then seed i else !(f (i+1)) := by
  induction u generalizing seed with
  | zero => exact ⟨seed, rfl, fun i hi => by omega⟩
  | succ u ih =>
    let v : Nat → Bool := fun i =>
      if i = u then (if fixed u then seed u else !(seed (u+1))) else seed i
    obtain ⟨g, hg, h⟩ := ih v
    refine ⟨fun i => if i ≤ u then g i else seed i, by simp [show ¬ u+1 ≤ u by omega], ?_⟩
    intro i hi
    by_cases he : i = u
    · subst i
      simp [hg, v, show ¬ u+1 ≤ u by omega]
    · have lt : i < u := by omega
      simp only [if_pos (show i ≤ u by omega), if_pos (show i+1 ≤ u by omega)]
      rw [h i lt]
      simp [v, he]

end E743.HybridRows
