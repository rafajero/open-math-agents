import NearbyCover
import Mathlib.Data.Nat.Prime

namespace A240712

def DivisibleThrough (n R : ℕ) : Prop := ∀ k, 0 < k → k ≤ R → k ∣ n

/-- In the band of radius R the only possible primes are n-1 and n+1. -/
theorem prime_in_band {n R p : ℕ} (hR : 2 ≤ R) (hn : 2*R < n)
    (hdiv : DivisibleThrough n R) (hp : Nat.Prime p)
    (lo : n ≤ p+R) (hi : p ≤ n+R) : p+1=n ∨ p=n+1 := by
  by_cases he : p=n
  · have h := hp.eq_one_or_self_of_dvd 2 (he.symm ▸ hdiv 2 (by omega) hR)
    omega
  by_cases h : n < p
  · let k := p-n
    have hk : 0<k := by dsimp [k]; omega
    have bound : k≤R := by dsimp [k]; omega
    have eq : p=n+k := by dsimp [k]; omega
    have hd : k ∣ p := eq ▸ Nat.dvd_add (hdiv k hk bound) (dvd_refl k)
    have := hp.eq_one_or_self_of_dvd k hd
    dsimp [k] at *
    omega
  · let k := n-p
    have hk : 0<k := by dsimp [k]; omega
    have bound : k≤R := by dsimp [k]; omega
    have eq : p=n-k := by dsimp [k]; omega
    have hd : k ∣ p := eq ▸ Nat.dvd_sub (by dsimp [k]; omega) (hdiv k hk bound) (dvd_refl k)
    have := hp.eq_one_or_self_of_dvd k hd
    dsimp [k] at *
    omega

theorem no_central_endpoint {n R d p : ℕ} (hd : d=6 ∨ d=12)
    (hR : 12 ≤ R) (hn : 2*R<n) (hdiv : DivisibleThrough n R)
    (lo : n+12 ≤ p+R) (hi : p+12 ≤ n+R) : ¬Endpoint Nat.Prime d p := by
  rintro ⟨hp,hf | hb⟩
  · have ha := prime_in_band (by omega) hn hdiv hp (by omega) (by omega)
    have hz := prime_in_band (by omega) hn hdiv hf (by omega) (by omega)
    omega
  · have ha := prime_in_band (by omega) hn hdiv hp (by omega) (by omega)
    have hz := prime_in_band (by omega) hn hdiv hb (by omega) (by omega)
    omega

theorem no_small_summand {n R p q : ℕ} (hn : 2*R<n) (hdiv : DivisibleThrough n R)
    (hp : Nat.Prime p) (hq : Nat.Prime q) (hs : p+q=2*n) : R<p := by
  by_cases h : R<p
  · exact h
  · have hd := hdiv p (by have := hp.two_le; omega) (by omega)
    have h2 : p ∣ n+n := Nat.dvd_add hd hd
    have he : q = (n+n)-p := by omega
    have hq' : p ∣ q := he ▸ Nat.dvd_sub (by omega) h2 (dvd_refl p)
    have := hq.eq_one_or_self_of_dvd p hq'
    have := hp.two_le
    omega

/-- Arbitrarily late targets defeat bounded smaller summands and a bounded midpoint band simultaneously. -/
theorem interior_witnesses (B L : ℕ) :
    ∃ n, L<n ∧ 4<n ∧ ∀ p q, p≤q → p+q=2*n →
      (Endpoint Nat.Prime 6 p ∨ Endpoint Nat.Prime 12 p) → Nat.Prime q →
      B<p ∧ p+B<n := by
  let R := B+18
  let a := L+2*R+1
  let n := a * Nat.factorial R
  have ha : a≤n := Nat.le_mul_of_pos_right a (Nat.factorial_pos R)
  have hn : 2*R<n := by dsimp [a] at ha; omega
  have hdiv : DivisibleThrough n R := by
    intro k hk hkr
    exact dvd_trans (Nat.dvd_factorial hk hkr) (dvd_mul_left _ _)
  refine ⟨n, by dsimp [a] at ha; omega, by dsimp [R] at hn; omega, ?_⟩
  intro p q ho hs hp hq
  have hpp : Nat.Prime p := hp.elim And.left And.left
  have hlarge := no_small_summand hn hdiv hpp hq hs
  constructor
  · dsimp [R] at hlarge; omega
  · by_cases h : p+B<n
    · exact h
    · have hr : 12≤R := by dsimp [R]; omega
      have lo : n+12≤p+R := by dsimp [R]; omega
      have hi : p+12≤n+R := by omega
      rcases hp with h6 | h12
      · exact False.elim (no_central_endpoint (Or.inl rfl) hr hn hdiv lo hi h6)
      · exact False.elim (no_central_endpoint (Or.inr rfl) hr hn hdiv lo hi h12)

theorem no_near_diagonal {n R d : ℕ} (hd : d=6 ∨ d=12) (hR : 18≤R)
    (hn : 2*R<n) (hdiv : DivisibleThrough n R) : ¬NearDiagonal Nat.Prime d (2*n) := by
  rintro ⟨x,y,⟨hx,hxd⟩,_,hxy,hclose,hs⟩
  have h₁ := prime_in_band (by omega) hn hdiv hx (by omega) (by omega)
  have h₂ := prime_in_band (by omega) hn hdiv hxd (by omega) (by omega)
  omega

theorem divisible_iff {n R : ℕ} (hR : 18≤R) (hn : 2*R<n) (hdiv : DivisibleThrough n R) :
    PairSum (fun p => Endpoint Nat.Prime 6 p ∨ Endpoint Nat.Prime 12 p) (2*n) ↔
    Covered Nat.Prime 6 (2*n) ∨ Covered Nat.Prime 12 (2*n) ∨ Mixed Nat.Prime (2*n) := by
  rw [full_cover Nat.Prime Nat.not_prime_zero]
  have h6 := no_near_diagonal (Or.inl rfl) hR hn hdiv
  have h12 := no_near_diagonal (Or.inr rfl) hR hn hdiv
  simp only [h6, h12, or_false]

#print axioms interior_witnesses
#print axioms divisible_iff
end A240712
