import Mathlib.Data.Finset.Card
import Mathlib.Data.Int.Order.Basic

/-!
# Relaying a rotated root through a second row
Rafael Jerônimo de Lima e Silva with OpenAI Codex, Erdős 743 ER20.

Exact arithmetic for oppositely oriented cuts, the change of root, and
a finite selection bound. The concentration and completion arguments
are separate from these identities.
-/

namespace E743.ER20

def site (s i : ℤ) := if i % 2 = 0 then s + i/2 else s - 1 - i/2
def charge (h i : ℤ) := min i (2*h - 1 - i)
def idx (h i : ℤ) := if i % 2 = 0 then i/2 else h - 1 - i/2
def owner (x y : ℤ) := (x+y+1)/2

theorem idxRange (h i : ℤ) (lo : 0 ≤ i) (hi : i ≤ 2*h-1) :
    0 ≤ idx h i ∧ idx h i < h := by
  unfold idx
  split <;> omega

theorem cutCost (h i : ℤ) : charge h i = charge h (2*idx h i) := by
  unfold charge idx
  split_ifs <;> omega

theorem equalPrice (h d e : ℤ) :
    charge h (2*d) = charge h (2*e) ↔ d = e := by
  unfold charge
  omega

theorem oppositeCuts (h i : ℤ) : idx h (2*h-1-i) = idx h i := by
  unfold idx
  split_ifs <;> omega

theorem readSite (h r i : ℤ) :
    site r i = r + idx h i ∨ site r i = r + idx h i - h := by
  unfold site idx
  split_ifs <;> omega

/-- P, W, X are consecutive, with P the old head of X. -/
theorem secondRow (t d : ℤ) :
    site t (2*d-1) = site t (2*d+1)+1 ∧
    site t (2*d) + site t (2*d+1) = 2*t-1 ∧
    site t (2*d) = t+d := by
  unfold site
  split_ifs <;> omega

theorem secondInterior (h d : ℤ) (lo : 1 ≤ d) (hi : d < h) :
    0 < 2*d-1 ∧ 2*d-1 < 2*d ∧ 2*d < 2*d+1 ∧ 2*d+1 ≤ 2*h-1 ∧
    idx h (2*d) = d := by
  unfold idx
  split <;> omega

/-- If two representatives agree at W, equality of the prices forces
equality of the two row classes. The variable z accounts for the wrap. -/
theorem differentPrices (h r i t d z : ℤ)
    (meet : site r i = site t (2*d) + z*(2*h))
    (sep : ∀ a : ℤ, r ≠ t + a*h) :
    charge h i ≠ charge h (2*d) := by
  intro eq
  rw [cutCost, equalPrice] at eq
  have W := (secondRow t d).2.2
  rw [show z*(2*h) = (z*2)*h from (Int.mul_assoc z 2 h).symm] at meet
  rcases readSite h r i with hi | hi
  · exact sep (z*2) (by omega)
  · apply sep (z*2+1)
    rw [Int.add_mul, Int.one_mul]
    omega

theorem singleSwapCollision (a u : ℤ) :
    owner (a-1) u = owner (u-1) a := by
  unfold owner
  omega

theorem ownerClose (a u v : ℤ) (e : owner (a-1) u = owner (v-1) a) :
    -1 ≤ u-v ∧ u-v ≤ 1 := by
  unfold owner at e
  omega

theorem tripleDistinct (a u v : ℤ)
    (au : a+1 < u ∨ u+1 < a) (av : a+1 < v ∨ v+1 < a)
    (uv : u+1 < v ∨ v+1 < u) :
    owner (a-1) u ≠ owner (u-1) v ∧ owner (u-1) v ≠ owner (v-1) a ∧
    owner (v-1) a ≠ owner (a-1) u := by
  unfold owner
  omega

theorem donorOffset (a s j : ℤ) :
    owner (a-1) (2*s+j-1) = s + (a+j-1)/2 := by
  unfold owner
  omega

theorem rotorAvoidsSource (h a s j : ℤ) (lo : 4 ≤ a) (hi : a ≤ 2*h-4)
    (bit : j = 0 ∨ j = 1) :
    s < owner (a-1) (2*s+j-1) ∧ owner (a-1) (2*s+j-1) < s+h := by
  rw [donorOffset]
  omega

/-- The cut in the first open row and the second cut give the original four sizes. -/
theorem lengthBalance (h i u d : ℤ) (i0 : 0 < i) (cut : i < u-1)
    (hi : u ≤ 2*h-2) (d0 : 1 ≤ d) (dh : d < h) :
    (u-i)+(2*h-u) = 2*h-i ∧
    1+(2*h-(2*d+1)) = 2*h-2*d ∧
    2 ≤ i+1 ∧ 2 ≤ 2*h-i ∧ 2 ≤ 2*d+1 ∧ 2 ≤ 2*h-2*d := by omega

/-- A relay preserves the total multiplicity of every edge. -/
theorem relayBalance (A B C p y w : ℕ)
    (ha : p ≤ A) (hb : y ≤ B) (hc : w ≤ C) :
    (A-p+y) + (B-y+w) + (C-w+p) = A+B+C := by omega

theorem spareCapacity (cap demand loss moved reserve : ℕ)
    (h : demand + loss + moved + reserve ≤ cap) :
    demand ≤ cap - (loss + moved + reserve) := by omega

theorem chooseOutside {α : Type*} (S V : Finset α)
    (large : V.card < S.card) : ∃ s ∈ S, s ∉ V := by
  by_contra h
  have incl : S ⊆ V := by
    intro s hs
    by_contra ne
    exact h ⟨s, hs, ne⟩
  exact (Nat.not_le_of_gt large) (Finset.card_le_card incl)

/-- A shared owner in the cyclic system means adjacent opposite ends. -/
theorem cyclicOwnerClose (a u v z h : ℤ)
    (same : owner (a-1) u = owner (v-1) a + z*h) :
    -1 ≤ u-v-2*(z*h) ∧ u-v-2*(z*h) ≤ 1 := by
  unfold owner at same
  omega

/-- The two rotations after a relay exchange the centre of just one arm. -/
theorem moveToFirst {α : Type*} (Y : α → Prop) (a u v : α)
    (atU : Y u) (atV : ¬ Y v) (atA : ¬ Y a)
    (s : α → α) (ha : s a = u) (hu : s u = v) (hv : s v = a) :
    Y (s a) ∧ ¬ Y (s u) ∧ ¬ Y (s v) := by
  rw [ha, hu, hv]
  exact ⟨atU, atV, atA⟩

theorem twoCosts (j m b : ℕ) (rem : 2*b ≤ 2*m + j) :
    b - m ≤ j/2 := by omega

end E743.ER20
