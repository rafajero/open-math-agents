import Mathlib.Data.Int.Order.Basic

/-!
# A transversal for balanced subdivided double stars

Rafael Jerônimo de Lima e Silva with OpenAI Codex, E743 ER21.
Arithmetic part of the construction. No graph packing theorem is asserted here.
-/

namespace E743.ER21

/-- Actual site 2j in the cyclic Walecki row indexed by 2i.
Its position is 4x modulo 4m−1. -/
def Site (m i j x : ℤ) : Prop :=
  1 ≤ j ∧ j < 2*m ∧
  ((0 < x ∧ x < m ∧ j = i+x) ∨
    (0 < -x ∧ -x < m ∧ (j = i-x-m ∨ j = i-x+m)))

def Entry (m i k a b x y : ℤ) : Prop :=
  1 ≤ i ∧ i < m ∧ 1 ≤ k ∧ k < m ∧
  Site m i a x ∧ Site m i b y ∧ a ≠ b ∧ (x-y=k ∨ y-x=k)

def OddRow (l i k a b x y : ℤ) : Prop :=
  (i=1 ∧ k=2*l ∧ a=2 ∧ b=4*l+1 ∧ x=1 ∧ y=1-2*l) ∨
  (2 ≤ i ∧ i ≤ l ∧ k=i ∧ a=i+1 ∧ b=2*l+2*i ∧ x=1 ∧ y=1-i) ∨
  (l+1 ≤ i ∧ i ≤ 2*l-1 ∧ k=i ∧ a=i+1 ∧ b=2*i+1 ∧ x=1 ∧ y=i+1) ∨
  (i=2*l ∧ k=1 ∧ a=2*l+1 ∧ b=2*l+2 ∧ x=1 ∧ y=2)

def EvenRow (l i k a b x y : ℤ) : Prop :=
  (i=1 ∧ k=2*l-1 ∧ a=2 ∧ b=4*l-1 ∧ x=1 ∧ y=2-2*l) ∨
  (i=2 ∧ k=l ∧ a=2*l+1 ∧ b=l+1 ∧ x=2*l-1 ∧ y=l-1) ∨
  (3 ≤ i ∧ i ≤ l-1 ∧ k=i ∧ a=i+1 ∧ b=2*l+2*i-1 ∧ x=1 ∧ y=1-i) ∨
  (i=l ∧ k=2 ∧ a=1 ∧ b=3 ∧ x= -l-1 ∧ y= -l-3) ∨
  (i=l+1 ∧ k=1 ∧ a=2*l+2 ∧ b=2*l+3 ∧ x=l+1 ∧ y=l+2) ∨
  (l+2 ≤ i ∧ i ≤ 2*l-1 ∧ k=i-1 ∧ a=i+1 ∧ b=2*i ∧ x=1 ∧ y=i)

theorem oddValid {l i k a b x y : ℤ} (hl : 1 ≤ l)
    (r : OddRow l i k a b x y) :
    Entry (2*l+1) i k a b x y ∧ a ≠ 1 ∧ b ≠ 1 := by
  unfold OddRow at r
  unfold Entry Site
  rcases r with h | h | h | h <;> omega

theorem evenValid {l i k a b x y : ℤ} (hl : 4 ≤ l)
    (r : EvenRow l i k a b x y) :
    Entry (2*l) i k a b x y ∧ a ≠ l+2 ∧ b ≠ l+2 := by
  unfold EvenRow at r
  unfold Entry Site
  rcases r with h | h | h | h | h | h <;> omega

theorem oddTotal {l i : ℤ} (hl : 1 ≤ l) (hi : 1 ≤ i) (hj : i ≤ 2*l) :
    ∃ k a b x y : ℤ, OddRow l i k a b x y := by
  unfold OddRow
  by_cases h : i = 1
  · exact ⟨2*l, 2, 4*l+1, 1, 1-2*l, by omega⟩
  by_cases g : i = 2*l
  · exact ⟨1, 2*l+1, 2*l+2, 1, 2, by omega⟩
  by_cases e : i ≤ l
  · exact ⟨i, i+1, 2*l+2*i, 1, 1-i, by omega⟩
  · exact ⟨i, i+1, 2*i+1, 1, i+1, by omega⟩

theorem evenTotal {l i : ℤ} (_hl : 4 ≤ l) (hi : 1 ≤ i) (hj : i < 2*l) :
    ∃ k a b x y : ℤ, EvenRow l i k a b x y := by
  unfold EvenRow
  by_cases h : i = 1
  · exact ⟨2*l-1, 2, 4*l-1, 1, 2-2*l, .inl ⟨h, rfl, rfl, rfl, rfl, rfl⟩⟩
  by_cases g : i = 2
  · exact ⟨l, 2*l+1, l+1, 2*l-1, l-1, .inr (.inl ⟨g, rfl, rfl, rfl, rfl, rfl⟩)⟩
  by_cases f : i = l
  · exact ⟨2, 1, 3, -l-1, -l-3, .inr (.inr (.inr (.inl ⟨f, rfl, rfl, rfl, rfl, rfl⟩)))⟩
  by_cases e : i = l+1
  · exact ⟨1, 2*l+2, 2*l+3, l+1, l+2, .inr (.inr (.inr (.inr (.inl ⟨e, rfl, rfl, rfl, rfl, rfl⟩))))⟩
  by_cases d : i < l
  · exact ⟨i, i+1, 2*l+2*i-1, 1, 1-i, .inr (.inr (.inl ⟨by omega, by omega, rfl, rfl, rfl, rfl, rfl⟩))⟩
  · exact ⟨i-1, i+1, 2*i, 1, i, .inr (.inr (.inr (.inr (.inr ⟨by omega, by omega, rfl, rfl, rfl, rfl, rfl⟩))))⟩

def Separate (k a b u p q : ℤ) : Prop :=
  k ≠ u ∧ a ≠ p ∧ a ≠ q ∧ b ≠ p ∧ b ≠ q

theorem oddSeparate {l i k a b x y j u p q v w : ℤ} (hl : 1 ≤ l) (ne : i ≠ j)
    (r : OddRow l i k a b x y) (s : OddRow l j u p q v w) : Separate k a b u p q := by
  unfold OddRow at r s
  unfold Separate
  rcases r with r | r | r | r <;> rcases s with s | s | s | s <;> omega

theorem evenSeparate {l i k a b x y j u p q v w : ℤ} (hl : 4 ≤ l) (ne : i ≠ j)
    (r : EvenRow l i k a b x y) (s : EvenRow l j u p q v w) : Separate k a b u p q := by
  unfold EvenRow at r s
  unfold Separate
  rcases r with r | r | r | r | r | r <;>
    rcases s with s | s | s | s | s | s <;> omega

theorem physicalRead {m i j x : ℤ} (h : Site m i j x) :
    (0 < x ∧ 2*i + 2*x = 2*j) ∨
    (x < 0 ∧ (2*i - 2*m - 2*x = 2*j ∨ 2*i - 2*m - 2*x = 2*j - 4*m)) := by
  unfold Site at h
  omega

theorem oppositeCost {m x y k : ℤ} (_hx : x > 0) (_hy : y < 0)
    (hk : k < m) (eq : x-y = k) :
    4*x < 4*m-1+4*y ∧ (4*m-1+4*y) - 4*x = (4*m-1)-4*k := by omega

theorem twoObstruction {a b x y : ℤ} (p : Site 2 1 a x) (q : Site 2 1 b y) :
    x-y ≠ 1 ∧ y-x ≠ 1 := by
  unfold Site at p q
  omega

theorem swapMarks {α : Type} [DecidableEq α] (a b t : α) :
    ((if a = t then 1 else 0 : ℕ) + (if b = t then 1 else 0 : ℕ)) =
    ((if b = t then 1 else 0 : ℕ) + (if a = t then 1 else 0 : ℕ)) := by
  exact Nat.add_comm _ _

theorem activeOdd {l : ℕ} (hl : 3 ≤ l) :
    2*(4 + ((l-1)%4 + (l-3)%4)) + 4 + 8 ≤ 28 := by omega

theorem activeEven {l : ℕ} (hl : 4 ≤ l) :
    2*(6 + ((l-3)%4 + (l-4)%4)) + 4 + 6 ≤ 32 := by omega

end E743.ER21
