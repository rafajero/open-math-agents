import MixedAlignment

namespace A240712

private theorem mod_five_nonzero {p : ℕ} (hp : p.Prime) (h : 5<p) : p%5 ≠ 0 := by
  intro hzero
  have hd : 5 ∣ p := Nat.dvd_of_mod_eq_zero hzero
  have := hp.eq_one_or_self_of_dvd 5 hd
  omega

/-- The roles in a positive mixed partition are forced modulo 5 in this class. -/
theorem forced_residues {n x y : ℕ} (hn : n%5=3) (hs : x+y=2*n)
    (hx : Lower Nat.Prime 6 x) (hy : Lower Nat.Prime 12 y)
    (lx : 5<x) (ly : 5<y) : x%5=2 ∧ y%5=4 := by
  have h1 := mod_five_nonzero hx.1 lx
  have h2 := mod_five_nonzero hx.2 (by omega)
  have h3 := mod_five_nonzero hy.1 ly
  have h4 := mod_five_nonzero hy.2 (by omega)
  omega

#print axioms forced_residues
end A240712
