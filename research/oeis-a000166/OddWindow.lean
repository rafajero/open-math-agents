import Mathlib.Data.Nat.Basic

/-!
# Which primes admit an odd representative below the half-way point?
VH02. Rafael Jerônimo de Lima e Silva (@rafajero), with Codex.
This is the index part of the comparison of A000166.R3.H2 and R1.H2.R4.H2.
The argument works for arbitrary positive odd moduli.
-/
namespace OddWindow

theorem smallRep {n q : ℕ} (hq : 0 < q) (hlt : q < n) :
    ∃ s : ℕ, 2 * s < n ∧ q ∣ n - s := by
  by_cases top : n < 2 * q
  · exact ⟨n - q, by omega, by rw [show n - (n - q) = q by omega]; exact Nat.dvd_refl _⟩
  exact ⟨n % q, by have := Nat.mod_lt n hq; omega, Nat.dvd_sub_mod n⟩

theorem oddRep {n q : ℕ} (hn : n % 2 = 0) (hq : q % 2 = 1) (hlt : q < n) :
    (∃ r : ℕ, r % 2 = 1 ∧ 2 * r < n ∧ q ∣ n - r) ↔ 3 * q ≤ n ∨ n < 2 * q := by
  constructor
  · rintro ⟨r, hr, h, m, e⟩
    by_cases hm : 3 ≤ m
    · have hi := Nat.mul_le_mul_left q hm
      omega
    have dis : m = 0 ∨ m = 1 ∨ m = 2 := by omega
    rcases dis with a | a | a <;> rw [a] at e <;> omega
  rintro (lo | hi)
  · by_cases near : n < 4 * q
    · refine ⟨n - 3 * q, by omega, by omega, 3, ?_⟩
      omega
    have hm := Nat.mod_lt n (show 0 < q by omega)
    have hd : q ∣ n - n % q := Nat.dvd_sub_mod n
    by_cases odd : n % q % 2 = 1
    · exact ⟨n % q, odd, by omega, hd⟩
    exact ⟨n % q + q, by omega, by omega, by
      rw [← Nat.sub_sub]
      exact Nat.dvd_sub hd (Nat.dvd_refl q)⟩
  exact ⟨n - q, by omega, by omega, by rw [show n - (n - q) = q by omega]; exact Nat.dvd_refl _⟩

theorem obstruction : ¬ ∃ r : ℕ, r % 2 = 1 ∧ 2 * r < 10024 ∧ 5009 ∣ 10024 - r := by
  rw [oddRep (by decide) (by decide) (by decide)]
  decide

end OddWindow
