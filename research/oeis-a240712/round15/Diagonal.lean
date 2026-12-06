import Exceptional

namespace A240712.Round15
private theorem avoid (z : ℕ) (hz : z.Prime) (h : 11<z) :
    ¬2∣z ∧ ¬3∣z ∧ ¬5∣z ∧ ¬11∣z := by
  have f (a : ℕ) (ha : 1<a) (hb : a≤11) (hd : a∣z) := hz.eq_one_or_self_of_dvd a hd
  constructor
  · intro hd; have := f 2 (by decide) (by decide) hd; omega
  constructor
  · intro hd; have := f 3 (by decide) (by decide) hd; omega
  constructor
  · intro hd; have := f 5 (by decide) (by decide) hd; omega
  · intro hd; have := f 11 (by decide) (by decide) hd; omega

theorem no_diagonal_330 {n g : ℕ} (hn : 300<n) (hm : 330∣n) (hg : g=3 ∨ g=6) :
    ¬NearDiagonal Nat.Prime (2*g) (2*n) := by
  intro hd
  obtain ⟨r,hr,s,hs,hh⟩ := (diagonal_iff n g hn hg).mp hd
  obtain ⟨a,b,c,d⟩ := hh
  have ha := avoid _ a (by rcases hg with h|h <;> rcases hs with h|h|h <;> omega)
  have hb := avoid _ b (by rcases hg with h|h <;> rcases hs with h|h|h <;> omega)
  have hc := avoid _ c (by rcases hg with h|h <;> rcases hs with h|h|h <;> omega)
  have hd' := avoid _ d (by rcases hg with h|h <;> rcases hs with h|h|h <;> omega)
  obtain ⟨m,hm⟩ := hm
  rcases hg with rfl|rfl <;> rcases hs with rfl|rfl|rfl <;>
    (have : r=0 ∨ r=1 ∨ r=2 ∨ r=3 ∨ r=4 ∨ r=5 := by omega) <;>
    rcases this with rfl|rfl|rfl|rfl|rfl|rfl <;> omega

theorem residual_330 {n : ℕ} (he : E6 n) (hm : 330∣n)
    (h12 : ¬Covered Nat.Prime 12 (2*n)) : Goal n ↔ Mixed Nat.Prime (2*n) := by
  have h6d := no_diagonal_330 (g:=3) he.1 hm (Or.inl rfl)
  have h12d := no_diagonal_330 (g:=6) he.1 hm (Or.inr rfl)
  change ¬NearDiagonal Nat.Prime 6 (2*n) at h6d
  change ¬NearDiagonal Nat.Prime 12 (2*n) at h12d
  rw [target_iff]; unfold Repair; have h6 := he.2; tauto

#print axioms no_diagonal_330
#print axioms residual_330
end A240712.Round15
