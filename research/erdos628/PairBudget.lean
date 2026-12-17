import GlobalSpread
namespace E628.Tight77
open Finset E628.Global E628.Block E628.Partners E628.Cross E628.Sync
variable {V : Type} [DecidableEq V] [Fintype V] (G : SimpleGraph V)
variable {W A B C Q T U : Finset V} {g : V → ℕ} {x y r h : V}
variable {J I : Finset (Finset V)}
open E628.Spread
theorem priceIdentity (s p g : ℤ) :
    loss p s g + loss p (s+5) g =
    5*p - 1 + (p-s-3)*(2*(p-s)-7) + (2*s+5)*(g-s-5) := by
  unfold E628.Spread.loss penalty
  nlinarith

theorem priceMin (s p g : ℤ) (hs : 0 ≤ s) (hg : s + 5 ≤ g) :
    5*p - 1 ≤ loss p s g + loss p (s+5) g := by
  rw [priceIdentity]
  have h : 0 ≤ (p-s-3)*(2*(p-s)-7) := by
    rcases le_or_gt (p-s) 3 with e|e
    · exact mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
    exact mul_nonneg (by omega) (by omega)
  have l := mul_nonneg (show 0 ≤ 2*s+5 by omega) (show 0 ≤ g-s-5 by omega)
  omega

theorem priceRigid (s p g : ℤ) (hs : 0 ≤ s) (hg : s + 5 ≤ g)
    (e : loss p s g + loss p (s+5) g ≤ 5*p - 1) :
    s = p-3 ∧ g = s+5 := by
  rw [priceIdentity] at e
  have a := mul_nonneg (show 0 ≤ 2*s by omega) (show 0 ≤ g-s-5 by omega)
  rcases lt_trichotomy (p-s) 3 with l|l|l
  · nlinarith [mul_nonneg_of_nonpos_of_nonpos (show p-s-2 ≤ 0 by omega)
      (show 2*(p-s)-7 ≤ 0 by omega)]
  · constructor
    · omega
    nlinarith
  nlinarith [mul_nonneg (show 0 ≤ p-s-3 by omega) (show 0 ≤ 2*(p-s)-8 by omega)]

theorem pairBudget (s t p g f D : ℤ) (hs : 0 ≤ s) (ht : 0 ≤ t)
    (hg : s + 5 ≤ g) (hf : t + 5 ≤ f)
    (a : loss p s g + loss p (t+5) f ≤ D)
    (b : loss p (s+5) g + loss p t f ≤ D) :
    5*p-1 ≤ D ∧ (D < 5*p → s = p-3 ∧ g = s+5 ∧ t = p-3 ∧ f = t+5) := by
  have h := priceMin s p g hs hg
  have k := priceMin t p f ht hf
  constructor
  · omega
  intro l
  have x := priceRigid s p g hs hg (by omega)
  have y := priceRigid t p f ht hf (by omega)
  exact ⟨x.1,x.2,y⟩

theorem orderBound (n m k E D a : ℤ)
    (mx : n ≤ 13) (mass : 3*m+k = 4*n-5) (low : 0 ≤ k) (hi : k ≤ m)
    (pairs : 2*E = 10+9*n-n*n+4*k)
    (core : 15-m ≤ D) (sub : D ≤ E)
    (exception : n = 12 → m = 11 → 0 ≤ a ∧ 5-a ≤ D ∧ 6+2*a ≤ 2*(E-D)) :
    n ≤ 11 := by
  by_contra bad
  rcases (show n = 12 ∨ n = 13 by omega) with rfl|rfl
  · norm_num at pairs
    have w := exception rfl (by omega)
    omega
  norm_num at pairs
  omega

#print axioms priceIdentity
#print axioms priceMin
#print axioms priceRigid
#print axioms pairBudget
#print axioms orderBound
end E628.Tight77
