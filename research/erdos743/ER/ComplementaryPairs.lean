import Mathlib.Data.Fintype.Card
import Mathlib.Algebra.Order.Ring.Int

/-!
Rafael Jerônimo de Lima e Silva with OpenAI Codex, ER09.
Complementary orders. Selection by successive exclusions, after ER08. The geometric
certificates for tripods and the decoding of the choices are external.
-/

namespace E743.ER09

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

theorem selectPair {v h c P L C : ℕ} (vp : v < P) (hl : h < L) (cc : c < C)
    (V : Fin v → Fin P → Prop) (A : Fin h → Fin P → Fin L → Prop)
    (B : Fin c → Fin P → Fin L → Fin C → Prop)
    (hv : ∀ i, Single (V i)) (ha : ∀ i p, Single (A i p))
    (hb : ∀ i p x, Single (B i p x)) :
    ∃ p x y, (∀ i, ¬ V i p) ∧ (∀ i, ¬ A i p x) ∧ ∀ i, ¬ B i p x y := by
  obtain ⟨p, hp⟩ := avoidPoint vp V hv
  obtain ⟨x, hx⟩ := avoidPoint hl (fun i => A i p) (fun i => ha i p)
  obtain ⟨y, hy⟩ := avoidPoint cc (fun i => B i p x) (fun i => hb i p x)
  exact ⟨p, x, y, hp, hx, hy⟩

theorem pairBudget {S T j : ℕ} (hst : S ≤ T)
    (hs : 768 * (18 * j + 2 * b + 11) ≤ 11 * S) :
    9 * j + b + 2 < S / 96 ∧ 18 * j + 2 * b + 2 < T / 64 ∧
    18 * j + 2 * b + 10 < 11 * S / 768 := by
  omega

theorem uniformPair {t d S j : ℕ} (hd : 2 * d ≤ t) (hb : b + d = t)
    (hj : j < d) (hs : 720 * t ≤ S + 480) :
    768 * (18 * j + 2 * b + 11) ≤ 11 * S := by
  omega

theorem uniformSingle {t d S j : ℕ} (hb : b + d = t)
    (hj : j + 2 * d < t) (hs : 720 * t ≤ S + 480) :
    3 * (5 * d + 3 * j) + 2 * (b + 4 * d + 2 * j) + 2 < S / 48 := by
  omega

theorem fixedBudget {t d S j : ℕ} (hd : 2 * d ≤ t) (hb : b + d = t)
    (hj : j < d) (hs : 256 * (10 * t - 5) ≤ S) :
    d ≤ S / 384 ∧ 2 * d + 2 * b + 16 * j + 10 < S / 256 := by
  omega

theorem complement {N a c : ℕ} (ha : 2 ≤ a) (hc : 2 ≤ c)
    (ha' : a ≤ N) (hc' : c ≤ N) :
    a + c = N + 2 ↔ (N - a) + (N - c) = N - 2 ∧ (a - 2) + (c - 2) = N - 2 := by
  omega

theorem prefixPartition {n S T : ℕ} (hn : S + T + 5 = n)
    {i : ℕ} :
    i < S + 2 ↔ ¬ (n - 2 - i < T + 2) := by
  omega

theorem spin (m j : ℤ) :
    - (m - 1 - j) - 1 = j - m ∧ - (-(m - 1 - j) - 1) = -j + m := by
  omega

theorem resourceBalance {t d : ℕ} (hd : 2 * d ≤ t) (hb : b + d = t) :
    5 * d + 3 * (t - 2 * d) = b + 2 * t ∧
    b + 4 * d + 2 * (t - 2 * d) = b + 2 * t := by
  omega

end E743.ER09
