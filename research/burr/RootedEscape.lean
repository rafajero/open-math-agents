import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Powerset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Union
import Mathlib.Data.Finset.Card

-- @rafajero with Codex. Standalone auxiliary result on finite oriented graphs.
-- In a host of chromatic number above 2*b+s, choose a single high-chromatic
-- induced part D. For every nonempty family X of roots in D, each allowed
-- to distribute q units over copies using at most b OTHER positions, there
-- is a root v such that, even after excluding ANY b positions, at least s*q
-- units of reverse availability remain among neighbours of v. Availability
-- is truncated subtraction. For occupancy frequencies use 0 <= w <= q.
-- When q=1 this includes nonroots as available and says nothing about
-- the orientation of the surviving edges. No tree embedding is asserted.
-- Checked in Lean 4.33.1 with reduced Mathlib imports.
-- N v is the shadow neighbourhood, X the eligible roots. w p v counts how
-- often a rooted copy at p uses v off its own root. Use zero rows off X.
namespace RootedEscape
open Finset
open scoped Classical
variable {V : Type} {X : Finset V} {N : V → Finset V} {w : V → V → ℕ}
  {q b s : ℕ}

theorem lowColumn (ne : X.Nonempty) (rows : ∀ p ∈ X, ∑ v ∈ X, w p v ≤ b*q) :
    ∃ v ∈ X, ∑ p ∈ X, w p v ≤ b*q := by
  apply exists_le_of_sum_le (g := fun _ => b*q) ne
  rw [sum_comm]
  exact sum_le_sum rows

theorem reverseMass (ne : X.Nonempty) (deg : ∀ v ∈ X, 2*b+s ≤ (N v).card)
    (rows : ∀ p ∈ X, ∑ v ∈ X, w p v ≤ b*q)
    (off : ∀ p ∉ X, ∀ v ∈ X, w p v = 0) :
    ∃ v ∈ X, ∀ F : Finset V, F.card ≤ b →
      s*q ≤ ∑ p ∈ N v \ F, (q - w p v) := by
  obtain ⟨v,hv,cap⟩ := lowColumn ne rows
  refine ⟨v,hv,?_⟩
  intro F hf
  let L := N v \ F
  have bound : ∑ p ∈ L, w p v ≤ b*q := by
    calc
      _ = ∑ p ∈ L ∩ X, w p v := by
        symm
        exact sum_subset inter_subset_left (fun p hp h =>
          off p (fun a => h (mem_inter.mpr ⟨hp,a⟩)) v hv)
      _ ≤ ∑ p ∈ X, w p v := sum_le_sum_of_subset inter_subset_right
      _ ≤ b*q := cap
  have size : b+s ≤ L.card := by
    have a := deg v hv
    have z : (N v).card - F.card ≤ L.card := le_card_sdiff F (N v)
    omega
  have cnt : (b+s)*q ≤ (∑ p ∈ L, w p v) + ∑ p ∈ L, (q - w p v) := by
    rw [← sum_add_distrib]
    calc
      _ ≤ L.card*q := Nat.mul_le_mul_right q size
      _ = ∑ _p ∈ L, q := (sum_const_nat (fun _ _ => rfl)).symm
      _ ≤ _ := sum_le_sum (by intro p _; omega)
  rw [Nat.add_mul] at cnt
  change s*q ≤ ∑ p ∈ L, (q - w p v)
  omega

theorem mutualChoices (ne : X.Nonempty) (deg : ∀ v ∈ X, 2*b+s ≤ (N v).card)
    (F : V → Finset V) (bound : ∀ p ∈ X, (F p).card ≤ b) :
    ∃ v ∈ X, ∀ K : Finset V, K.card ≤ b →
      s ≤ ((N v \ K).filter fun p => p ∉ X ∨ v ∉ F p).card := by
  let w : V → V → ℕ := fun p v => if p ∈ X ∧ v ∈ F p then 1 else 0
  have row : ∀ p ∈ X, ∑ v ∈ X, w p v ≤ b*1 := by
    intro p hp
    simp only [w,hp,true_and,← sum_filter,Nat.mul_one,sum_const,Nat.nsmul_eq_mul]
    exact (card_le_card (show X.filter (fun v => v ∈ F p) ⊆ F p from
      fun _ h => (mem_filter.mp h).2)).trans (bound p hp)
  obtain ⟨v,hv,h⟩ := reverseMass ne deg row (by intro p hp v _; simp [w,hp])
  refine ⟨v,hv,?_⟩
  intro K hK
  have z := h K hK
  rw [Nat.mul_one] at z
  refine z.trans ?_
  rw [card_eq_sum_ones, sum_filter]
  apply sum_le_sum
  intro p _
  by_cases a : p ∈ X <;> by_cases d : v ∈ F p <;> simp [w,a,d]

-- Painting interface and palette extension adapted from prior work by @rafajero.
-- The core selection adapts BurrPool.coreAt.
variable {A : V → V → Prop} {C L : Finset V}
def Paint (A : V → V → Prop) (B : Finset V) (p : ℕ) : Prop :=
  ∃ f : V → ℕ, (∀ x ∈ B, f x < p) ∧ ∀ x ∈ B, ∀ y ∈ B, A x y → f x ≠ f y

theorem addColor {v : V} {f : V → ℕ} {a t : ℕ}
    (ori : ∀ x y, A x y → ¬ A y x)
    (small : ∀ x ∈ C, f x < t)
    (good : ∀ x ∈ C, ∀ y ∈ C, A x y → f x ≠ f y)
    (ha : a < t)
    (miss : ∀ y ∈ C, A v y ∨ A y v → f y ≠ a) :
    Paint A (insert v C) t := by
  refine ⟨fun x => if x = v then a else f x,?_,?_⟩
  · intro x hx
    dsimp only
    split
    · exact ha
    next ne => exact small _ ((mem_insert.mp hx).resolve_left ne)
  intro x hx y hy e
  dsimp only
  split_ifs with i j j
  · subst x y
    exact (ori _ _ e e).elim
  · subst x
    exact (miss _ ((mem_insert.mp hy).resolve_left j) (.inl e)).symm
  · subst y
    exact miss _ ((mem_insert.mp hx).resolve_left i) (.inr e)
  exact good _ ((mem_insert.mp hx).resolve_left i) _ ((mem_insert.mp hy).resolve_left j) e

theorem palette {v : V} {P : V → Prop} [DecidablePred P] {n : ℕ}
    (ori : ∀ x y, A x y → ¬ A y x) (col : Paint A C n)
    (blocked : ¬ Paint A (insert v C) n)
    (cover : ∀ y ∈ C, A v y ∨ A y v → P y) :
    n ≤ (C.filter P).card := by
  obtain ⟨f,b,d⟩ := col
  have h : range n ⊆ (C.filter P).image f := by
    intro a ha
    by_contra h
    exact blocked (addColor ori b d (mem_range.mp ha) fun y hy e eq =>
      h (mem_image.mpr ⟨y,mem_filter.mpr ⟨hy,cover y hy e⟩,eq⟩))
  simpa only [card_range] using (card_le_card h).trans card_image_le

theorem criticalPart (ori : ∀ x y, A x y → ¬ A y x)
    {d : ℕ} (big : ¬ Paint A L d) :
    ∃ D ⊆ L, ¬ Paint A D d ∧
      ∀ v ∈ D, d ≤ (D.filter fun p => A v p ∨ A p v).card := by
  obtain ⟨D,hd,mini⟩ := exists_min_image (L.powerset.filter fun Z => ¬Paint A Z d)
    Finset.card ⟨L,mem_filter.mpr ⟨mem_powerset.mpr Subset.rfl,big⟩⟩
  obtain ⟨h,hard⟩ := mem_filter.mp hd
  have sub := mem_powerset.mp h
  refine ⟨D,sub,hard,?_⟩
  intro v hv
  have col : Paint A (D.erase v) d := by
    by_contra bad
    have := mini _ (mem_filter.mpr ⟨mem_powerset.mpr ((erase_subset _ _).trans sub),bad⟩)
    exact (not_lt.mpr this) (card_lt_card (erase_ssubset hv))
  have no : ¬Paint A (insert v (D.erase v)) d := by rwa [insert_erase hv]
  exact (palette (P := fun y => A v y ∨ A y v) ori col no (fun _ _ => id)).trans
    (card_le_card (filter_subset_filter _ (erase_subset _ _)))

theorem coreReverse (ori : ∀ x y, A x y → ¬ A y x)
    (big : ¬ Paint A L (2*b+s)) :
    ∃ D ⊆ L, ¬ Paint A D (2*b+s) ∧
      ∀ X ⊆ D, X.Nonempty → ∀ (q : ℕ) (w : V → V → ℕ),
      (∀ p ∈ X, ∑ v ∈ X, w p v ≤ b*q) →
      (∀ p ∉ X, ∀ v ∈ X, w p v = 0) →
      ∃ v ∈ X, ∀ F : Finset V, F.card ≤ b →
        s*q ≤ ∑ p ∈ (D.filter fun p => A v p ∨ A p v) \ F, (q - w p v) := by
  obtain ⟨D,h,high,deg⟩ := criticalPart ori big
  exact ⟨D,h,high,fun X x n _ _ rows off =>
    reverseMass (N := fun v => D.filter fun p => A v p ∨ A p v)
      n (fun v m => deg v (x m)) rows off⟩

end RootedEscape
