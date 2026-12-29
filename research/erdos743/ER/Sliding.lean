import Mathlib.Data.Fintype.Card
import Mathlib.Algebra.Order.Ring.Int

/-!
Rafael Jerônimo de Lima e Silva with OpenAI Codex, ER08.
Simultaneous selection under affine exclusions. The geometric
certificates for tripods and the decoding of the choices are external.
-/

namespace E743.ER08

variable {b J : ℕ}

def Single {X : Type*} (P : X → Prop) : Prop :=
  ∀ x y, P x → P y → x = y

theorem avoidPoint (h : b < J) (P : Fin b → Fin J → Prop)
    (hp : ∀ i, Single (P i)) : ∃ x, ∀ i, ¬ P i x := by
  classical
  by_contra hn
  push Not at hn
  choose f hf using hn
  have hi : Function.Injective f := by
    intro x y he
    have hx := hf x
    rw [he] at hx
    exact hp (f y) x y hx (hf y)
  have hle := Fintype.card_le_of_injective f hi
  simp only [Fintype.card_fin] at hle
  omega

def Thin (P : Fin J → Fin J → Prop) : Prop :=
  Single (fun x => ∃ y, P x y) ∨ ∀ x, Single (P x)

theorem escapeGrid (h : b < J) (P : Fin b → Fin J → Fin J → Prop)
    (hp : ∀ i, Thin (P i)) : ∃ x y, ∀ i, ¬ P i x y := by
  let V := fun i x => (∃ y, P i x y) ∧ Single (fun z => ∃ y, P i z y)
  have hv : ∀ i, Single (V i) := by
    intro i x y hx hy
    exact hx.2 x y hx.1 hy.1
  obtain ⟨x, hx⟩ := avoidPoint h V hv
  refine ⟨x, avoidPoint h (fun i => P i x) ?_⟩
  intro i
  rcases hp i with hi | hi
  · intro y z hy _
    exact (hx i ⟨⟨y, hy⟩, hi⟩).elim
  · exact hi x

theorem affineThin (a d c : ℤ) (ha : a ≠ 0 ∨ d ≠ 0) :
    Thin (J := J) (fun x y => a * (x.val : ℤ) + d * (y.val : ℤ) = c) := by
  by_cases hd : d = 0
  · left
    have hn := ha.resolve_right (not_not.mpr hd)
    rintro x y ⟨u, hu⟩ ⟨v, hv⟩
    simp only [hd, zero_mul, add_zero] at hu hv
    exact Fin.ext (Int.ofNat_inj.mp (mul_left_cancel₀ hn (hu.trans hv.symm)))
  · right
    intro x y z hy hz
    have he := add_left_cancel (hy.trans hz.symm)
    exact Fin.ext (Int.ofNat_inj.mp (mul_left_cancel₀ hd he))

def label (m x : ℤ) := min x (2 * m - 1 - x)

theorem uniqueFee (m x y : ℤ) (h : x % 2 = y % 2)
    (he : label m x = label m y) : x = y := by
  unfold label at he
  omega

theorem complementaryFee (m x y : ℤ) (h : x % 2 ≠ y % 2)
    (he : label m x = label m y) : x + y = 2 * m - 1 := by
  unfold label at he
  omega

def budget (t j : ℕ) := 9 * j + 2 * (t + 2 * j) + 2

theorem rankBound {t j S : ℕ} (h : 48 * (13 * j + 2 * t + 3) ≤ S) :
    budget t j < S / 48 := by
  unfold budget
  omega

theorem topRange {N t j : ℕ} (ht : 2 ≤ t) (hj : j < t)
    (hN : 720 * t ≤ N + 476) :
    max 768 (48 * (13 * j + 2 * t + 3)) ≤ N - 2 * (t - 1 - j) - 4 := by
  omega

/-- Each admissible prefix may produce its own list of forbidden lines. -/
theorem selectAll (t : ℕ) {State : Type*} (valid : ℕ → State → Prop)
    (init : ∃ s, valid 0 s) (S : ℕ → ℕ)
    (size : ∀ j < t, 48 * (13 * j + 2 * t + 3) ≤ S j)
    (step : ∀ j < t, ∀ s, valid j s →
        ∃ P : Fin (budget t j) → Fin (S j / 48) → Fin (S j / 48) → Prop,
          (∀ i, Thin (P i)) ∧
          ∀ x y, (∀ i, ¬ P i x y) → ∃ s', valid (j + 1) s') :
    ∃ s, valid t s := by
  suffices aux : ∀ j ≤ t, ∃ s, valid j s from aux t le_rfl
  intro j
  induction j with
  | zero => exact fun _ => init
  | succ j ih =>
    intro hj
    obtain ⟨s, hs⟩ := ih (by omega)
    obtain ⟨P, hp, go⟩ := step j hj s hs
    obtain ⟨x, y, hxy⟩ := escapeGrid (rankBound (size j hj)) P hp
    exact go x y hxy

end E743.ER08
