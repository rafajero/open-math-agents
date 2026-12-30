/- Erdős 580, OH13. Rafael Jerônimo de Lima e Silva with Codex.
Arithmetic for weighted center selection, including the simultaneous
charge of rev13. No graph extraction or regularity assertion here. -/
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace E580.OH13

/-- Cleared discriminant identity for the entire family of tangents. -/
theorem discriminant (p g b : ℝ) :
    (p^2 + 4*(1+p)*g) *
      ((1-g)*((p^2 + 4*(1+p)*g)*b^2 - 4*(1+p)*g*b) + g) =
    (1-g)*((p^2 + 4*(1+p)*g)*b - 2*(1+p)*g)^2 +
      g*(2*(1+p)*g - p)^2 := by
  ring

theorem quadratic (p g b : ℝ) (hp : 0 ≤ p) (hg : 0 < g) (hg' : g < 1) :
    0 ≤ (1-g)*((p^2 + 4*(1+p)*g)*b^2 - 4*(1+p)*g*b) + g := by
  have h : 0 < p^2 + 4*(1+p)*g :=
    add_pos_of_nonneg_of_pos (sq_nonneg _) (mul_pos (by linarith) hg)
  apply nonneg_of_mul_nonneg_right _ h
  rw [discriminant]
  exact add_nonneg (mul_nonneg (by linarith) (sq_nonneg _))
    (mul_nonneg hg.le (sq_nonneg _))

/-- b = s/(1-g), g = 1-2m. Costs and the failed certificate
are entered after multiplying by the positive denominators. -/
theorem tangent (p g b c v : ℝ) (hp : 0 ≤ p) (hg : 0 < g) (hg' : g < 1)
    (hb : 0 < b) (hb' : b ≤ 1)
    (cost : g + (1-g)*b + (1-g)^2*b*(1-b)*v ≤ c*((1-g)*b))
    (bad : (2+p^2)*(1-g) - (2+p)^2*g ≤ v*(1-g)) :
    2 + (2+2*p^2)*(1/2 - (g+(1-g)*b)) ≤ c := by
  have h := mul_le_mul_of_nonneg_left bad
    (mul_nonneg (mul_nonneg (sub_nonneg.mpr hg'.le) hb.le) (sub_nonneg.mpr hb'))
  apply le_of_mul_le_mul_right _ (mul_pos (sub_pos.mpr hg') hb)
  linarith only [cost, h, quadratic p g b hp hg hg']

theorem deficit (r z w : ℝ) (h : r ≤ 5*z/4) (h' : r ≤ w-z) :
    r ≤ 5*w/9 := by
  linarith

/-- Balance the losses using high-degree neighbors and the extra
demand on the same second witness outside the barrier. -/
theorem compensation (s l f w p e r a : ℝ)
    (hl : l ≤ s) (hf : s-l ≤ f) (hp : 0 ≤ p) (he : 0 ≤ e)
    (hr : r ≤ 5*w*p/9) (ha : 5*(s-l)*p/9 ≤ a) :
    s*r ≤ l*r + a*e + 5*f*p*max (w-e) 0/9 := by
  have h := mul_le_mul_of_nonneg_left hr (sub_nonneg.mpr hl)
  have h' := mul_le_mul_of_nonneg_right ha he
  have h₁ := mul_le_mul_of_nonneg_right hf
    (mul_nonneg hp (le_max_right (w-e) 0))
  have h₂ := mul_le_mul_of_nonneg_left (le_max_left (w-e) 0)
    (mul_nonneg (sub_nonneg.mpr hl) hp)
  linarith only [h, h', h₁, h₂]

theorem twoThirds (a b x y : ℝ) (hb : 0 ≤ b) (h : 3*b ≤ 2*a)
    (hx : 2 ≤ x) (hy : 2*x+y ≤ 6) :
    b*x+(a-b)*y ≤ 2*a := by
  linarith only [mul_le_mul_of_nonneg_left hy (show 0 ≤ a-b by linarith),
    mul_le_mul_of_nonneg_right h (sub_nonneg.mpr hx)]

theorem highShare (a b x y : ℝ) (h : b ≤ a) (hs : 25*a ≤ 33*b)
    (hy : 1 ≤ y) (hc : 25*x+8*y ≤ 68) :
    b*x+(a-b)*y ≤ a+7*b/5 := by
  have hx : x ≤ 12/5 := by linarith
  linarith only [mul_le_mul_of_nonneg_left hc (sub_nonneg.mpr h),
    mul_le_mul_of_nonneg_left hx (show 0 ≤ 33*b-25*a by linarith)]

theorem midShare (a b x y : ℝ) (h : b ≤ a) (hs : 33*b ≤ 25*a)
    (hx : 2 ≤ x) (hc : 25*x+8*y ≤ 68) :
    b*x+(a-b)*y ≤ (9*a-b)/4 := by
  linarith only [mul_le_mul_of_nonneg_left hc (sub_nonneg.mpr h),
    mul_le_mul_of_nonneg_left hx (show 0 ≤ 25*a-33*b by linarith)]

/-- Residual list estimate with unequal capacities. -/
theorem residual (a b d load size loss buffer : ℝ)
    (hd : d ≤ size) (hl : load ≤ 1) (hloss : loss ≤ load*size)
    (budget : a-b+buffer ≤ (1-load)*d) :
    a-b+buffer ≤ size-loss := by
  linarith only [hloss, budget, mul_le_mul_of_nonneg_left hd (sub_nonneg.mpr hl)]

end E580.OH13
