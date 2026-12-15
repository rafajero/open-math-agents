import Optional

/-!
# The cost of a missed column
LKS-17, @rafajero with Codex. This separates the numerical part of the
argument from the permutation argument, retaining every local deficit.
-/
open SimpleGraph Finset LKS_H2
namespace LKS.Demand
variable {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]

/-- A certificate ruling out all column excesses controls the total degree
with a simultaneous correction from every underfull column. -/
theorem deficit {H : Finset (Fin n)} {P : ℕ} (w : Fin n → ℕ)
    (cap : ∀ Y : Finset (Fin n), (∑ x ∈ H, degIn G Y x) ≤ P + ∑ y ∈ Y, w y) :
    (∑ x ∈ H, G.degree x) + ∑ y, (w y - degIn G H y) ≤ P + ∑ y, w y := by
  classical
  let Y := univ.filter fun y => w y ≤ degIn G H y
  have big := cap Y
  rw [sum_degIn_comm] at big
  have add : (∑ y, degIn G H y) + ∑ y, (w y - degIn G H y) =
      (∑ y ∈ Y, degIn G H y) + ∑ y ∈ Yᶜ, w y := by
    rw [← sum_add_distrib,← sum_add_sum_compl Y]
    congr 1
    · apply sum_congr rfl
      intro y h
      have l : w y ≤ degIn G H y := (mem_filter.mp h).2
      omega
    apply sum_congr rfl
    intro y h
    have l : ¬ w y ≤ degIn G H y := fun hh =>
      mem_compl.mp h (mem_filter.mpr ⟨mem_univ _,hh⟩)
    omega
  have tot : (∑ y, degIn G H y) = ∑ x ∈ H, G.degree x := by
    rw [sum_degIn_comm]
    exact sum_congr rfl (fun _ _ => degIn_univ _ _)
  rw [tot] at add
  rw [add,← sum_add_sum_compl Y w,← Nat.add_assoc]
  exact Nat.add_le_add_right big _

/-- The two kinds of columns have different costs. -/
theorem cost {H : Finset (Fin n)} {a u c m t : ℕ}
    (hu : 1 ≤ u) (hc : 1 ≤ c) (hm : u+c=m) (ha : u+t=a)
    (cap : ∀ Y : Finset (Fin n), (∑ x ∈ H, degIn G Y x) ≤
      (c-1)*H.card+(u-1)*Y.card+t*(Y ∩ Hᶜ).card) :
    (∑ x ∈ H, G.degree x) +
      ∑ y, ((if y ∈ H then u-1 else a-1) - degIn G H y) ≤
      (m-2)*H.card + (a-1)*Hᶜ.card := by
  classical
  let w (y : Fin n) := if y ∈ H then u-1 else a-1
  have price (Y : Finset (Fin n)) :
      ∑ y ∈ Y, w y = (u-1)*Y.card+t*(Y ∩ Hᶜ).card := by
    have same (y) : w y = (u-1)+(if y ∈ Hᶜ then t else 0) := by
      by_cases h : y ∈ H
      · simp [w,h]
      simp [w,h]; omega
    have eq : Y.filter (fun y => y ∈ Hᶜ) = Y ∩ Hᶜ := by ext; simp
    simp_rw [same]
    rw [sum_add_distrib,← sum_filter,eq]
    simp [Nat.mul_comm]
  have main := deficit (G := G) (H := H) (P := (c-1)*H.card) w
    (fun Y => by rw [price,← Nat.add_assoc];exact cap Y)
  have all : ∑ y, w y = (u-1)*H.card + (a-1)*Hᶜ.card := by
    rw [← sum_add_sum_compl H]
    have l : (∑ y ∈ H, w y) = ∑ _ ∈ H, (u-1) :=
      sum_congr rfl (fun y h => if_pos h)
    have r : (∑ y ∈ Hᶜ, w y) = ∑ _ ∈ Hᶜ, (a-1) :=
      sum_congr rfl (fun y h => if_neg (mem_compl.mp h))
    rw [l,r]; simp [Nat.mul_comm]
  rw [all,← Nat.add_assoc,← Nat.add_mul,show c-1+(u-1) = m-2 by omega] at main
  exact main

/-- The slack at the non-strict threshold vanishes pointwise. -/
theorem rigid {k a u m : ℕ} {H : Finset (Fin n)}
    (high : ∀ x ∈ H, k ≤ G.degree x) (med : Hᶜ.card ≤ H.card)
    (two : 2 ≤ a) (boundary : m-2+(a-1) ≤ k)
    (cap : (∑ x ∈ H, G.degree x) +
      ∑ y, ((if y ∈ H then u-1 else a-1) - degIn G H y) ≤
      (m-2)*H.card+(a-1)*Hᶜ.card) :
    Hᶜ.card = H.card ∧ (∀ x ∈ H, G.degree x = k) ∧
    (∀ y ∈ H, u-1 ≤ degIn G H y) ∧ (∀ y ∈ Hᶜ, a-1 ≤ degIn G H y) := by
  have bottom : k*H.card ≤ ∑ x ∈ H, G.degree x := by
    simpa only [sum_const,smul_eq_mul,Nat.mul_comm] using
      (sum_le_sum (s := H) (f := fun _ => k) (g := fun i => G.degree i) high)
  have big := Nat.mul_le_mul_right H.card boundary
  rw [Nat.add_mul] at big
  have eq : Hᶜ.card = H.card := by
    by_contra bad
    have := Nat.mul_lt_mul_of_pos_left (show Hᶜ.card < H.card by omega)
      (show 0 < a-1 by omega)
    omega
  rw [eq] at cap
  have same (x) (hx : x ∈ H) : G.degree x = k := by
    by_contra ne
    have ex : (∑ _ ∈ H, k) < ∑ z ∈ H, G.degree z :=
      sum_lt_sum (f := fun _ => k) (g := fun i => G.degree i) high ⟨x,hx,lt_of_le_of_ne (high x hx) (Ne.symm ne)⟩
    rw [sum_const,smul_eq_mul,Nat.mul_comm] at ex
    omega
  have li (y) : (if y ∈ H then u-1 else a-1) ≤ degIn G H y := by
    have le := single_le_sum (s := univ)
      (f := fun z => (if z ∈ H then u-1 else a-1) - degIn G H z)
      (fun _ _ => Nat.zero_le _) (mem_univ y)
    omega
  exact ⟨eq,same,fun y h => by simpa [h] using li y,
    fun y h => by simpa [mem_compl.mp h] using li y⟩

end LKS.Demand
