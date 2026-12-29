import Mathlib.Data.Finset.Card
import Mathlib.Data.Int.Order.Basic
import Mathlib.Order.Interval.Finset.Nat

/-!
# Balanced lifts of cyclic phases
Rafael Jerônimo de Lima e Silva with OpenAI Codex, E743 ER19.
Arithmetic of a two-to-one lift, contacts and admissible offsets.
The probabilistic construction and the packing theorem are external.
-/

namespace E743.ER19

def rise (k t : ℕ) (b : Bool) := if b then t + k else t
def back (k t : ℕ) (b : Bool) := rise k t b / 2

theorem riseRange (k t : ℕ) (ht : t < k) (b : Bool) : rise k t b < 2*k := by
  cases b <;> simp [rise] <;> omega

theorem riseUnique (k t u : ℕ) (ht : t < k) (hu : u < k) (b d : Bool) :
    rise k t b = rise k u d ↔ t = u ∧ b = d := by
  cases b <;> cases d <;> simp [rise] <;> omega

theorem riseOnto (k x : ℕ) (hx : x < 2*k) :
    ∃ t : ℕ, ∃ b : Bool, t < k ∧ rise k t b = x := by
  by_cases h : x < k
  · exact ⟨x, false, h, rfl⟩
  · refine ⟨x-k, true, by omega, ?_⟩
    simp [rise]; omega

theorem backRange (k t : ℕ) (ht : t < k) (b : Bool) : back k t b < k := by
  have := riseRange k t ht b
  unfold back
  omega

theorem backFiber (k t u : ℕ) (b : Bool) :
    back k t b = u ↔ rise k t b = 2*u ∨ rise k t b = 2*u+1 := by
  unfold back
  omega

theorem twoInputs (k u : ℕ) (hu : u < k) :
    ∃ t r : ℕ, ∃ b d : Bool, t < k ∧ r < k ∧ (t,b) ≠ (r,d) ∧
      ∀ w : ℕ, ∀ a : Bool, w < k →
        (back k w a = u ↔ (w,a) = (t,b) ∨ (w,a) = (r,d)) := by
  obtain ⟨t,b,ht,H⟩ := riseOnto k (2*u) (by omega)
  obtain ⟨r,d,hr,J⟩ := riseOnto k (2*u+1) (by omega)
  refine ⟨t,r,b,d,ht,hr,?_,?_⟩
  · intro he
    cases he
    omega
  · intro w a hw
    rw [backFiber, ← J, ← H, riseUnique k w t hw ht, riseUnique k w r hw hr]
    simp

theorem liftContact (k t : ℕ) (b : Bool) :
    2*back k t b + rise k t b % 2 = t + (if b then k else 0) := by
  unfold back
  cases b <;> simp only [rise, Bool.false_eq_true, if_false, if_true] <;> omega

theorem contactMod (k t s : ℕ) (b : Bool) (hs : s % k = back k t b) :
    (2*s + rise k t b % 2) % k = t % k := by
  calc
    _ = (2*(s % k) + rise k t b % 2) % k := by simp [Nat.two_mul, Nat.add_mod]
    _ = (t + (if b then k else 0)) % k := by rw [hs, liftContact]
    _ = _ := by cases b <;> simp

theorem physicalPair (s t i j : ℕ) (hs : 0 < s) (ht : 0 < t)
    (hi : i ≤ 1) (hj : j ≤ 1) :
    2*s+i-1 = 2*t+j-1 ↔ s = t ∧ i = j := by omega

theorem halfCarry (h s i : ℕ) (hs : s < h) (hi : i ≤ 1)
    (hn : 2*s+1 ≠ h) :
    2*s+i = (if 2*s < h then 0 else h) + (2*s % h + i) ∧ 2*s % h + i < h := by
  have hx : 2*s % h = if 2*s < h then 2*s else 2*s-h := by
    split
    · exact Nat.mod_eq_of_lt (by omega)
    · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
  rw [hx]
  split <;> omega

theorem cyclicPair (h e d : ℕ) (he : 0 < e) (hd : 0 < d) (hh : e+d < h) :
    0 < 2*e ∧ 2*e < 2*(e+d) ∧ 2*(e+d) < 2*h-1 ∧
      2*(e+d)-2*e = 2*d ∧ (2*h-1-2*e)-(2*h-1-2*(e+d)) = 2*d := by omega

theorem pairCount (h d : ℕ) :
    (Finset.Ico 1 (h-d)).card = h-d-1 := by simp

theorem bothWindows (L i : ℕ) (priority : ℕ → ℕ)
    (left : ∀ a : ℕ, a ≤ L → a ≠ i → priority i < priority a)
    (right : priority i < priority (L+1)) :
    ∀ a : ℕ, a ≤ L → a+1 ≠ i → priority i < priority (a+1) := by
  intro a ha ne
  by_cases h : a+1 ≤ L
  · exact left _ h ne
  · have eq : a+1 = L+1 := by omega
    rwa [eq]

end E743.ER19
