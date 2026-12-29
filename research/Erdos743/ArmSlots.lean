import Mathlib.Init

/-!
# The budget and the two orientations of an even-order exchange

Erdős 743 AD95, Rafael Jerônimo de Lima e Silva with OpenAI Codex.
The independent supervisor suggested the permutation of sources and the extra
saving from consecutive positions at the seam. These are arithmetic lemmas.
The construction of the paths realizing the slots is separate.
-/

namespace E743.ArmSlots

/-- A third consecutive pair is available if all exceptional positions are new. -/
theorem changes (b p t : Nat) (positive : 1 ≤ b) (count : p ≤ 2*b+6)
    (two : t+2 ≤ 2*p) (third : p = 2*b+6 → t+3 ≤ 2*p) :
    t+2*p ≤ 29*b := by
  omega

theorem resources (e t h : Nat) (pos : 1 ≤ e) (ht : t ≤ e) (hh : h ≤ 29*e) :
    t+h ≤ 30*e ∧ t+2*h+2 ≤ 61*e := by
  omega

theorem protectedBudget (n e p f : Nat) (pos : 1 ≤ e) (hp : p ≤ 8*e)
    (hf : f ≤ 61*e) (hn : 6000*e ≤ n) :
    4*p + 3*(2*p+2) + 5*((8*f+6)/2 + 1 + 30*e) + 20 < (n-6)/4 := by
  omega

theorem endSafe (n j : Nat) (h : j < n) (free : 2 ≤ min j (n-1-j)) :
    2 ≤ j ∧ j+3 ≤ n := by
  omega

def g (k : Int) : Int := if k%2 = 0 then 1-k/2 else (k+1)/2

theorem sources (m i j : Int) (hi : 1 ≤ i) (hi' : i ≤ m)
    (hj : 1 ≤ j) (hj' : j ≤ m) :
    -m < g i - g j ∧ g i - g j < m ∧ (g i = g j → i = j) := by
  unfold g
  split <;> split <;> omega

def forwardY (m k : Nat) : Nat :=
  if k%2 = 0 then m+k/2-1 else m-(k-1)/2

def reverseY (m k : Nat) : Nat :=
  if k%2 = 0 then k/2 else 2*m-(k+1)/2

def forwardX (m k : Nat) : Nat :=
  if k%2 = 0 then m+k/2 else m-(k+1)/2

def reverseX (m k : Nat) : Nat :=
  if k%2 = 0 then k/2-1 else 2*m-(k-1)/2

theorem pathOffsets (m d : Nat) (hm : 2 ≤ m) (lo : 2 ≤ d) (hi : d ≤ 2*m-2) :
    ∃ k, 1 ≤ k ∧ k ≤ m ∧ (forwardY m k = d ∨ (3 ≤ k ∧ reverseY m k = d)) := by
  by_cases a : 2*d ≤ m
  · refine ⟨2*d, by omega, by omega, Or.inr ⟨by omega, ?_⟩⟩
    unfold reverseY
    split <;> omega
  by_cases b : 2*(2*m-d) ≤ m+1
  · refine ⟨2*(2*m-d)-1, by omega, by omega, Or.inr ⟨by omega, ?_⟩⟩
    unfold reverseY
    split <;> omega
  by_cases c : d ≤ m
  · refine ⟨2*(m-d)+1, by omega, by omega, Or.inl ?_⟩
    unfold forwardY
    split <;> omega
  · refine ⟨2*(d-m+1), by omega, by omega, Or.inl ?_⟩
    unfold forwardY
    split <;> omega

theorem broomOffsets (m d : Nat) (hm : 3 ≤ m) (lo : 1 ≤ d) (hi : d < 2*m)
    (avoid : d+2 ≤ m ∨ m+2 ≤ d) :
    ∃ k, 3 ≤ k ∧ k ≤ m ∧ (forwardX m k = d ∨ reverseX m k = d) := by
  by_cases a : 2*(d+1) ≤ m
  · refine ⟨2*(d+1), by omega, by omega, Or.inr ?_⟩
    unfold reverseX
    split <;> omega
  by_cases b : d ≤ m
  · refine ⟨2*(m-d)-1, by omega, by omega, Or.inl ?_⟩
    unfold forwardX
    split <;> omega
  by_cases c : 2*(d-m) ≤ m
  · refine ⟨2*(d-m), by omega, by omega, Or.inl ?_⟩
    unfold forwardX
    split <;> omega
  · refine ⟨2*(2*m-d)+1, by omega, by omega, Or.inr ?_⟩
    unfold reverseX
    split <;> omega


/-- In a clockwise list starting at residue one, the shortened first arm
creates a boundary at m exactly when the old cumulative length was m. -/
theorem boundary (m s : Nat) (pos : 1 ≤ s) :
    1+(s-1) = m ↔ s=m := by
  omega

/-- A long path can pay two distinct spokes by reversing its first segment. -/
theorem twoSpokes (m : Nat) (hm : 2 ≤ m) :
    m-1 ≠ 0 ∧ 1 ≠ m ∧ m-1 < 2*m ∧ 1 < 2*m := by
  omega
end E743.ArmSlots
