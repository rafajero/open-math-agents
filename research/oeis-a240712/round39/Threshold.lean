import Resonance

namespace A240712.Round39
open Round29 Round38

private theorem prime_factor (m : Nat) (lo : 2≤m) : ∃ r, PrimeD r ∧ r∣m := by
  induction m using Nat.strongRecOn with
  | ind m ih =>
    by_cases prime : PrimeD m
    · exact ⟨m,prime,Nat.dvd_refl _⟩
    · have bad : ∃ d, 1<d ∧ d<m ∧ d∣m := by
        apply Classical.byContradiction
        intro hn
        exact prime ⟨lo,fun d h1 h2 h3 => hn ⟨d,h1,h2,h3⟩⟩
      obtain ⟨d,h1,h2,h3⟩ := bad
      obtain ⟨p,hp,dv⟩ := ih d h2 (by omega)
      exact ⟨p,hp,Nat.dvd_trans dv h3⟩

theorem square_or_prime {x z k : Nat} (lo : 2≤x) (free : Free z x)
    (next : ∀ r, PrimeD r → z<r → k≤r) : PrimeD x ∨ k*k≤x := by
  by_cases px : PrimeD x
  · exact .inl px
  · have t : ∃ s, Trial x s := Classical.byContradiction (fun h => px ((trial_prime lo).mpr h))
    obtain ⟨s,hs,sq,dv⟩ := t
    obtain ⟨r,pr,rs⟩ := prime_factor s (by omega)
    have above : z<r := by
      apply Nat.lt_of_not_ge
      intro le
      exact free r pr le (Nat.dvd_trans rs dv)
    have le := Nat.le_trans (next r pr above) (Nat.le_of_dvd (by omega : 0<s) rs)
    exact .inr (Nat.le_trans (Nat.mul_le_mul le le) sq)

theorem mirror_prime {T z k x q : Nat} (w : Wheel z T) (e : x+q=T)
    (pq : PrimeD q) (large : z<q) (lo : 2≤x) (small : x<k*k)
    (next : ∀ r, PrimeD r → z<r → k≤r) : PrimeD x :=
  (square_or_prime lo (reflect_free w e (large_prime_free pq large)) next).resolve_right
    (by omega)

#print axioms square_or_prime
#print axioms mirror_prime
end A240712.Round39
