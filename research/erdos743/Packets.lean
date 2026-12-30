import Mathlib.Logic.Equiv.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! Erdős 743 · RC20 · Rafael Jerônimo de Lima e Silva with OpenAI Codex.
The step by @kumagi. These lemmas handle the two-edge exchange and
packing degree groups in lots under explicit incidence hypotheses. -/
namespace Packets
open Finset
variable {V : Type*} [DecidableEq V]

theorem seed (x w z c : V) (xw : x ≠ w) (xz : x ≠ z) (wz : w ≠ z)
    (cx : c ≠ x) (cw : c ≠ w) (cz : c ≠ z) :
    ({x,w} : Finset V) ≠ {w,z} ∧
    ({c,w} : Finset V) ≠ {c,z} ∧
    Disjoint ({({x,w} : Finset V), {w,z}} : Finset (Finset V)) {{c,w},{c,z}} := by
  have ne : ({x,w} : Finset V) ≠ {w,z} := fun h => by
    have a : x ∈ ({w,z} : Finset V) := h ▸ (by simp : x ∈ ({x,w} : Finset V))
    simp [xw,xz] at a
  have nw : ({c,w} : Finset V) ≠ {c,z} := fun h => by
    have a : w ∈ ({c,z} : Finset V) := h ▸ (by simp : w ∈ ({c,w} : Finset V))
    simp [Ne.symm cw,wz] at a
  refine ⟨ne,nw,disjoint_left.mpr ?_⟩
  intro a ha hb
  have h : c ∈ a := by
    simp at hb
    rcases hb with rfl|rfl <;> simp
  simp at ha
  rcases ha with rfl|rfl <;> simp [cx,cw,cz] at h

theorem packet (D : Finset ℕ) (count : ℕ → ℕ) (M : ℕ)
    (divides : ∀ j ∈ D, j ∣ M)
    (enough : (∑ j ∈ D, (M-j)) < ∑ j ∈ D, count j*j) :
    ∃ j ∈ D, ∃ t ≤ count j, t*j = M := by
  by_contra! h
  apply (not_le_of_gt enough)
  apply sum_le_sum
  intro j hj
  obtain ⟨t,ht⟩ := divides j hj
  have hh : count j < t := by
    by_contra! hn
    exact h j hj t hn (by rw [ht,Nat.mul_comm])
  have m := Nat.mul_le_mul_right j hh
  rw [Nat.succ_mul, Nat.mul_comm t j, ← ht] at m
  omega

theorem capacity (D : Finset ℕ) (count : ℕ → ℕ) (M k : ℕ)
    (divides : ∀ j ∈ D, j ∣ M)
    (enough : M*k+(∑ j ∈ D, (M-j)) ≤ ∑ j ∈ D, count j*j)
    (pos : 0 < M) :
    k ≤ ∑ j ∈ D, (count j*j)/M := by
  have h : ∀ j ∈ D, count j*j ≤ M*((count j*j)/M)+(M-j) := by
    intro j hj
    have e := Nat.mod_add_div (count j*j) M
    have l := Nat.mod_lt (count j*j) pos
    have dv : j ∣ (count j*j)%M := Nat.dvd_mod_iff (divides j hj) |>.mpr (dvd_mul_left j _)
    obtain ⟨t,ht⟩ := dv
    obtain ⟨u,hu⟩ := divides j hj
    have tu : t < u := Nat.lt_of_mul_lt_mul_left (by rw [← ht,← hu];exact l : j*t < j*u)
    have m := Nat.mul_le_mul_left j tu
    rw [Nat.mul_succ,← ht,← hu] at m
    omega
  have s := sum_le_sum h
  rw [sum_add_distrib, ← mul_sum] at s
  exact Nat.le_of_mul_le_mul_left (by omega) pos

theorem step (N H d r M i k C a lost : ℕ)
    (bal : N ≤ 1+H+lost+a) (cost : lost ≤ d*(r+2+2*M*i))
    (hi : i < k) (room : H+d*(r+2+2*M*(k-1))+C+2 ≤ N) :
    C < a := by
  have h := Nat.mul_le_mul_left (2*M) (show i ≤ k-1 by omega)
  have l := Nat.mul_le_mul_left d (Nat.add_le_add_left h (r+2))
  omega

theorem orient (A B E q N : ℕ) (mass : A+B ≤ 3*E)
    (room : 4*q+3*E+8 ≤ 2*N) :
    2*q+A+4 ≤ N ∨ 2*q+B+4 ≤ N := by omega

/-- Swap the old star hub w with c, then change its leaf x to w.
This permutation acts only on the selected row. -/
theorem shift (w x c : V) (wx : w ≠ x) (cw : c ≠ w) (cx : c ≠ x) :
    ∃ f : V → V, Function.Injective f ∧ f w = c ∧ f x = w ∧
      ∀ y, y ≠ x → y ≠ w → y ≠ c → f y = y := by
  let e := (Equiv.swap w c).trans (Equiv.swap x w)
  refine ⟨e, e.injective, ?_, ?_, ?_⟩
  · simp [e, Equiv.swap_apply_def, cw, cx]
  · simp [e, Equiv.swap_apply_def, Ne.symm wx, Ne.symm cx]
  · intro y yx yw yc
    simp [e, Equiv.swap_apply_def, yx, yw, yc]

theorem terminal (N D B M k C a : ℕ) (bal : N ≤ D + B + a + 2)
    (room : D+B+M*k+C+2 ≤ N) : M*k+C ≤ a := by omega

end Packets
