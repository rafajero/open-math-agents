import Exceptional
import Mathlib.Data.Nat.ModEq

namespace A240712.Round15
def Survives (b g r s : ℕ) : Prop :=
  let z := b+2310-r-s
  Nat.Coprime z 2310 ∧ Nat.Coprime (z+2*g) 2310 ∧ Nat.Coprime (z+2*r) 2310 ∧
    Nat.Coprime (z+2*r+2*g) 2310
def Possible (b : ℕ) := ∃ g, (g=3 ∨ g=6) ∧ ∃ r<g, ∃ s, (s=0 ∨ s=g ∨ s=2*g) ∧ Survives b g r s

private theorem primeUnit {z : ℕ} (hz : z.Prime) (lo : 11<z) : Nat.Coprime z 2310 := by
  have h (p : ℕ) (h1 : 0<p) (h2 : p≤11) : z.Coprime p :=
    hz.coprime_iff_not_dvd.mpr (fun hd => by have := Nat.le_of_dvd h1 hd; omega)
  exact ((((h 2 (by decide) (by decide)).mul_right (h 3 (by decide) (by decide))).mul_right
    (h 5 (by decide) (by decide))).mul_right (h 7 (by decide) (by decide))).mul_right (h 11 (by decide) (by decide))

theorem wheel_necessary {n g : ℕ} (hn : 300<n) (hg : g=3 ∨ g=6)
    (hd : NearDiagonal Nat.Prime (2*g) (2*n)) : Possible (n%2310) := by
  obtain ⟨r,hr,s,hs,hh⟩ := (diagonal_iff n g hn hg).mp hd
  have hsmall : r+s≤18 := by rcases hg with h|h <;> rcases hs with h|h|h <;> omega
  let x := n-r-s
  let z := n%2310+2310-r-s
  have hmod : Nat.ModEq 2310 z x := by
    apply Nat.ModEq.add_right_cancel' (r+s)
    have hz : z+(r+s)=n%2310+2310 := by dsimp [z]; omega
    have hx : x+(r+s)=n := by dsimp [x]; omega
    rw [hz,hx]
    unfold Nat.ModEq; omega
  have transfer (v : ℕ) (hp : (x+v).Prime) : (z+v).Coprime 2310 := by
    have hu := primeUnit hp (by dsimp [x]; omega)
    exact (hmod.add_right v).gcd_eq.trans hu
  obtain ⟨a,b,c,d⟩ := hh
  refine ⟨g,hg,r,hr,s,hs,?_⟩
  exact ⟨by simpa using transfer 0 (by simpa [x] using a),transfer _ b,transfer _ c,
    by simpa [Nat.add_assoc] using transfer (2*r+2*g) (by simpa [x,Nat.add_assoc] using d)⟩

theorem residual_wheel {n : ℕ} (he : E6 n) (hw : ¬Possible (n%2310))
    (hc : ¬Covered Nat.Prime 12 (2*n)) : Goal n ↔ Mixed Nat.Prime (2*n) := by
  have h6 : ¬NearDiagonal Nat.Prime 6 (2*n) := fun h =>
    hw (wheel_necessary (g:=3) he.1 (Or.inl rfl) h)
  have h12 : ¬NearDiagonal Nat.Prime 12 (2*n) := fun h =>
    hw (wheel_necessary (g:=6) he.1 (Or.inr rfl) h)
  rw [target_iff]; unfold Repair; have hh := he.2; tauto
#print axioms wheel_necessary
#print axioms residual_wheel
end A240712.Round15
