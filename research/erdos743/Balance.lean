import Mathlib

/-!
# A pair of donations after one leaf edge
Erdős 743 BF05, Rafael Jerônimo de Lima e Silva (@rafajero) with Codex.
Arithmetic for the fixed-base argument. The degree sum and charging
interpretations are assumptions, not formalized graph lemmas here.
-/
namespace E743.Balance

theorem site (k h own near : ℕ) (pos : 1 ≤ k) (inside : h ≤ k)
    (weight : (k = 1 → own ≤ 2) ∧ (k = 2 → own ≤ 1) ∧ (3 ≤ k → own = 0))
    (cost : near ≤ 2*(k-h)) (leaf : k = 1 → near ≤ k-h) :
    own + near + h ≤ 2*k+1 := by omega

theorem cap (N j D H : ℕ) (lower : 2 ≤ j)
    (initial : j = 2 → D + 2 ≤ 3*(N-2) ∧ D + 6 ≤ 3*(N-2) + H)
    (later : 3 ≤ j → D + j*(j-1)/2 + 3 ≤ 3*(N-2)) :
    2*D + j*(j-1) + 6 ≤ 6*(N-2) + H := by
  rcases lower.eq_or_lt with h|h
  · subst j
    have := initial rfl
    omega
  have e : 2 ∣ j*(j-1) := by
    rcases Nat.even_or_odd j with h'|h'
    · exact dvd_mul_of_dvd_left h'.two_dvd _
    · exact dvd_mul_of_dvd_right (by obtain ⟨x,hx⟩ := h'; omega) _
  have := later h
  omega

theorem positive (N j : ℤ) (big : 16 ≤ N) (lo : 2 ≤ j) :
    0 < N*N-19*N+50+j*(j-1) := by
  nlinarith [mul_nonneg (sub_nonneg.mpr big) (sub_nonneg.mpr big),
    mul_nonneg (sub_nonneg.mpr lo) (sub_nonneg.mpr lo)]

theorem second (N j D H S : ℤ) (big : 16 ≤ N) (lo : 2 ≤ j)
    (cap' : 2*D+j*(j-1)+6 ≤ 6*(N-2)+H)
    (mass : 2*S = N*(N-1)-j*(j+1)+4*(N-1-j)) :
    2*(N-3)+2*D+3*(N-1-j) < S+H := by
  nlinarith only [cap',mass,positive N j big lo]

end E743.Balance
