import MixedAlignment

namespace A240712

/-- Test divisors 2 through k+1, using only natural-number remainders. -/
private def noDiv (p : ℕ) : ℕ → Bool
  | 0 => true
  | k+1 => decide (p = k+2 ∨ p % (k+2) ≠ 0) && noDiv p k

private theorem noDiv_sound {p k : ℕ} (h : noDiv p k=true) :
    ∀ d, 2≤d → d≤k+1 → d<p → ¬d ∣ p := by
  induction k with
  | zero => intro d lo hi; omega
  | succ k ih =>
    simp only [noDiv, Bool.and_eq_true, decide_eq_true_eq] at h
    intro d lo hi hlt hd
    by_cases he : d=k+2
    · have hz : p % (k+2) = 0 := he ▸ Nat.mod_eq_zero_of_dvd hd
      rcases h.1 with heq | hne
      · omega
      · exact hne hz
    · exact ih h.2 d lo (by omega) hlt hd

private def primeTest (p : ℕ) : Bool :=
  decide (2≤p ∧ p<2025) && noDiv p 43

private theorem primeTest_sound {p : ℕ} (h : primeTest p=true) : Nat.Prime p := by
  simp only [primeTest, Bool.and_eq_true, decide_eq_true_eq] at h
  have hs : Nat.sqrt p < 45 := Nat.sqrt_lt.mpr h.1.2
  have hsmall : Nat.sqrt p < p := Nat.sqrt_lt_self (by omega)
  exact Nat.prime_def_le_sqrt.mpr ⟨h.1.1,fun d lo hi => noDiv_sound h.2 d lo (by omega) (by omega)⟩

private def witnessOK (n x : ℕ) : Bool :=
  decide (x≤2*n) && primeTest x && primeTest (x+6) &&
    primeTest (2*n-x) && primeTest (2*n-x+12)

private def verifies (s : ℕ) : List ℕ → Bool
  | [] => true
  | x::xs => witnessOK s x && verifies (s+1) xs

private theorem verified_interval (s : ℕ) (xs : List ℕ) (hv : verifies s xs = true) :
    ∀ n, s ≤ n → n < s+xs.length → BaseMixed Nat.Prime (2*n) := by
  induction xs generalizing s with
  | nil => intro n hlo hhi; simp at hhi; omega
  | cons x xs ih =>
    simp only [verifies, Bool.and_eq_true, decide_eq_true_eq] at hv
    intro n hlo hhi
    simp only [List.length_cons] at hhi
    by_cases he : n=s
    · subst n
      have h := hv.1
      simp only [witnessOK, Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨⟨⟨⟨hx,hp⟩,h6⟩,hq⟩,h12⟩ := h
      exact ⟨x,2*s-x,⟨primeTest_sound hp,primeTest_sound h6⟩,⟨primeTest_sound hq,primeTest_sound h12⟩,by omega⟩
    · exact ih (s+1) hv.2 n (by omega) (by omega)

set_option maxRecDepth 10000 in
private def certificate : List ℕ := [
  5, 5, 7, 5, 7, 13, 5, 5, 7, 11, 11, 13, 5, 5, 7, 11,
  11, 13, 5, 7, 31, 5, 7, 37, 11, 13, 31, 5, 5, 7, 11, 5,
  7, 5, 7, 13, 11, 13, 67, 17, 23, 31, 5, 7, 31, 11, 5, 7,
  5, 7, 13, 11, 13, 97, 17, 23, 61, 23, 37, 31, 41, 5, 7, 47,
  11, 13, 5, 5, 7, 11, 11, 13, 17, 5, 7, 23, 11, 13, 107, 17,
  31, 5, 7, 37, 11, 13, 31, 5, 5, 7, 11, 11, 13, 17, 17, 61,
  23, 5, 7, 41, 11, 13, 47, 5, 7, 41, 11, 13, 47, 17, 31, 5,
  5, 7, 11, 11, 13, 5, 7, 37, 11, 13, 73, 5, 7, 31, 5, 7,
  37, 11, 13, 61, 5, 5, 7, 11, 11, 13, 5, 7, 61, 11, 13, 67,
  17, 31, 31, 23, 37, 37, 41, 31, 103, 47, 37, 193, 41, 53, 97, 47,
  61, 61, 53, 67, 67, 83, 5, 7, 107, 11, 13, 5, 7, 157, 11, 13,
  151, 17, 97, 31, 23, 5, 7, 107, 11, 13, 101, 17, 157, 41, 23, 193,
  5, 7, 31, 11, 5, 7, 17, 11, 13, 23, 5, 7, 167, 11, 13, 5,
  5, 7, 11, 11, 13, 5, 7, 31, 11, 13, 37, 17, 31, 31, 5, 7,
  37, 11, 13, 67, 17, 37, 61, 5, 7, 67, 11, 13, 61, 5, 7, 67,
  11, 5, 7, 5, 7, 13, 11, 13, 97, 17, 23, 103, 5, 7, 31, 11,
  13, 37, 17, 37, 193, 23, 47, 307, 47, 31, 271, 53, 37, 61, 41, 61,
  67, 47, 67, 73, 5, 7, 157, 11, 13, 151, 17, 67, 157, 23, 73, 97,
  107, 31, 103, 5, 7, 367, 11, 13, 193, 17, 5, 7, 23, 5, 7, 107,
  11, 13, 131, 5, 7, 41, 11, 13, 47, 5, 7, 53, 11, 13, 5, 7,
  31, 5, 7, 37, 11, 13, 31, 17, 5, 7, 23, 11, 13, 167, 17, 61,
  41, 23, 67, 41, 83, 31, 47, 277, 37, 53, 41, 73, 227, 47, 103, 233,
  53, 97, 131, 73, 61, 83, 107, 67, 83, 5, 7, 227, 11, 13, 101, 5,
  7, 101, 11, 13, 107, 17, 31, 173, 5, 7, 5, 7, 13, 11, 13, 37,
  17, 23, 151, 23, 47, 31, 233, 31, 37, 347, 37, 61, 5, 7, 67, 11,
  13, 73, 5, 5, 7, 11, 11, 13, 17, 17, 73, 5, 7, 97, 11, 13,
  31, 17, 37, 37, 23, 41, 97, 47, 31, 103, 53, 37, 457, 41, 61, 61,
  47, 67, 67, 53, 73, 73, 647, 61, 151, 83, 67, 157, 101, 73, 271, 107,
  97, 97, 83, 5, 7, 107, 11, 13, 443, 17, 307, 101, 23, 193, 5, 7,
  31, 11, 13, 37, 5, 7, 193, 11, 13, 727, 17, 31, 151, 23, 37, 61,
  41, 31, 67, 5, 7, 73, 11, 13, 367, 17, 61, 331, 23, 67, 271, 173,
  5, 7, 557, 11, 13, 41, 5, 7, 47, 11, 13, 5, 5, 7, 11, 11,
  13, 17, 17, 31, 23, 5, 7, 107, 11, 13, 5, 5, 7, 11, 11, 13,
  17, 17, 31, 23, 23, 37, 107, 31, 31, 257, 37, 37, 41, 41, 73, 5,
  7, 61, 5, 7, 67, 11, 13, 61, 17, 67, 67, 23, 5, 7, 107, 11,
  13, 41, 17, 97, 41, 23, 103, 47, 97, 31, 53, 61, 37, 5, 7, 151,
  11, 13, 157, 17, 53, 151, 23, 157, 61, 83, 31, 67, 5, 7, 73, 11,
  13, 157, 17, 83, 151, 23, 5, 7, 191, 11, 13, 167, 17, 103, 5, 7,
  607, 11, 13, 31, 17, 227, 37, 23, 5, 7, 227, 11, 13, 101, 17, 1117,
  41, 23, 61, 47, 227, 31, 53, 223, 37, 227, 41, 271, 5, 5, 7, 11,
  11, 13, 5, 5, 7, 11, 11, 13, 17, 17, 31, 5, 7, 37, 11, 13,
  31, 17, 37, 37, 23, 41, 97, 47, 31, 61, 53, 37, 67, 41, 61, 61,
  47, 67, 67, 53, 73, 73, 5, 7, 331, 11, 13, 97, 17, 73, 103, 23,
  97, 97, 83, 31, 103, 107, 37, 991, 41, 97, 367, 47, 103, 373, 53, 367,
  367, 131, 61, 223, 947, 67, 151, 5, 7, 157, 11, 13, 151, 5, 7, 157,
  11, 5, 7, 17, 11, 13, 23, 5, 7, 41, 11, 13, 47, 5, 7, 41,
  11, 13, 5, 7, 31, 5, 7, 37, 11, 13, 31, 5, 7, 37, 11, 13,
  67, 5, 7, 61, 11, 13, 67, 17, 31, 61, 23, 5, 7, 41, 11, 13,
  47, 17, 103, 41, 23, 97, 47, 61, 31, 5, 7, 37, 11, 5, 7, 5,
  7, 13, 11, 13, 307, 17, 23, 61, 23, 37, 31, 41, 5, 7, 5, 7,
  13, 5, 5, 7, 11, 11, 13, 17, 17, 31, 23, 23, 37, 347, 31, 31,
  41, 37, 37, 41, 41, 193, 47, 47, 61, 53, 5, 7, 107, 11, 13, 101,
  17, 67, 107, 23, 73, 83, 227, 31, 83, 83, 37, 257, 41, 103, 5, 7,
  97, 11, 13, 103, 5, 7, 61, 11, 13, 67, 5, 7, 73, 11, 13, 277,
  17, 31, 271, 23, 5, 7, 41, 5, 7, 47, 11, 13, 41, 17, 157, 47,
  23, 31, 53, 67, 31, 83, 5, 7, 227, 11, 13, 83, 5, 7, 101, 11,
  13, 83, 17, 31, 101, 23, 37, 5, 7, 31, 11, 13, 37, 17, 41, 223,
  23, 47, 61, 131, 31, 67, 347, 37, 61, 41, 107, 67, 47, 83, 73, 53,
  5, 7, 173, 5, 7, 167, 11, 13, 5, 7, 97, 11, 13, 31, 5, 7,
  31, 11, 13, 37, 5, 7, 1291, 11, 13, 307, 17, 31, 61, 23, 37, 61,
  41, 31, 67, 47, 37, 73, 41, 67, 157, 47, 61, 751, 53, 67, 97, 83,
  61, 97, 257, 67, 103, 83, 73, 367, 101, 103, 193, 83, 97, 331, 101, 5,
  7, 107, 11, 13]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem certificate_ok : verifies 5 certificate = true := by decide

set_option maxRecDepth 10000 in
theorem positive_mixed_to_1000 (n : ℕ) (lo : 5≤n) (hi : n≤1000) :
    BaseMixed Nat.Prime (2*n) := by
  have hlen : certificate.length = 996 := by decide
  exact verified_interval 5 certificate certificate_ok n lo (by omega)

#print axioms positive_mixed_to_1000
end A240712
