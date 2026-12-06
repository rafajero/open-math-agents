import PairSieve

namespace A240712.Round38
open Round29

def Wheel (z T : Nat) := ∀ r, PrimeD r → r≤z → r∣T
def Free (z x : Nat) := ∀ r, PrimeD r → r≤z → ¬r∣x

theorem reflect_free {z T x y : Nat} (w : Wheel z T) (e : x+y=T)
    (hy : Free z y) : Free z x := by
  intro r hp small divides
  have h : r ∣ x+y := e ▸ w r hp small
  exact hy r hp small ((Nat.dvd_add_iff_right divides).mpr h)

theorem large_prime_free {z q : Nat} (h : PrimeD q) (large : z<q) : Free z q := by
  intro r hp small
  exact h.2 r (by have := hp.1;omega) (by omega)

theorem phase_zero {z p q : Nat} (w : Wheel z (p+q)) (lo : 12≤p) (hi : 6≤q)
    (a : Free z (p+6)) (b : Free z (q+12)) :
    Free z (p-12) ∧ Free z (q-6) :=
  ⟨reflect_free w (show p-12+(q+12)=p+q by omega) b,
   reflect_free w (show q-6+(p+6)=p+q by omega) a⟩

theorem phase_neg12 {z p q : Nat} (w : Wheel z (p+q+12))
    (a : Free z (p+6)) (b : Free z q) :
    Free z (p+12) ∧ Free z (q+6) :=
  ⟨reflect_free w (show p+12+q=p+q+12 by omega) b,
   reflect_free w (show q+6+(p+6)=p+q+12 by omega) a⟩

#print axioms reflect_free
#print axioms large_prime_free
#print axioms phase_zero
#print axioms phase_neg12
end A240712.Round38
