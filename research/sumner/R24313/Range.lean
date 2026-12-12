import Four
open Finset SumnerUniversalTournamentConjecture
namespace SumnerLowDegree.Run

theorem scale (M x y u v r t : ℕ)
    (pos : 31 < M) (sql : 2*r*t < 31*u*v)
    (one : u*(M-31) ≤ r*x) (two : v*((M-30)) ≤ t*y) :
    2*(M-31)*((M-30)) < 31*(x*y) := by
  have h := Nat.mul_le_mul one two
  rw [show u*(M-31)*(v*((M-30))) = u*v*((M-31)*((M-30))) by ac_rfl,
      show r*x*(t*y)=r*t*(x*y) by ac_rfl] at h
  have g := Nat.mul_lt_mul_of_pos_right sql (show 0 < (M-31)*((M-30)) from Nat.mul_pos (by omega) (by omega))
  have j := lt_of_lt_of_le g (show 31*u*v*((M-31)*((M-30))) ≤ 31*(r*t*(x*y)) by
    rw [show 31*u*v*((M-31)*((M-30)))=31*(u*v*((M-31)*((M-30)))) by ac_rfl]
    exact Nat.mul_le_mul_left _ h)
  by_contra! bad
  have b := Nat.mul_le_mul_left (r*t) bad
  exact not_le_of_gt j (by
    rw [show 2*r*t*((M-31)*((M-30)))=r*t*(2*(M-31)*((M-30))) by ac_rfl,
      show 31*(r*t*(x*y))=r*t*(31*(x*y)) by ac_rfl]
    exact b)

theorem twins {a s : ℕ} (ha : 2 ≤ a) (hi : a ≤ 2*s) (hs : 66 ≤ s) :
    Budget7 a s s ((504*s-259)/127) 30 := by
  unfold Budget7
  refine ⟨ha,by omega,by omega,by omega,by omega,by omega,by omega,by omega,by omega,?_⟩
  apply scale _ _ _ 12686 4304 29069 29069 (by omega) (by decide) <;> omega

theorem product (x y z : ℕ) (lo : y ≤ x) (hi : x ≤ 4*y) (sum : 3*z ≤ x+2*y) :
    z*z ≤ x*y := by
  have pos := Nat.mul_le_mul_left (x-y) hi
  rw [Nat.sub_mul,Nat.sub_mul,show x*(4*y)=4*(x*y) by ac_rfl,
      show y*(4*y)=4*(y*y) by ac_rfl,Nat.mul_comm y x] at pos
  have h := Nat.mul_le_mul sum sum
  rw [show 3*z*(3*z)=9*(z*z) by rw [show 9=3*3 by decide]; ac_rfl,
    Nat.add_mul,Nat.mul_add,Nat.mul_add,show x*(2*y)=2*(x*y) by ac_rfl,
    show 2*y*x=2*(x*y) by ac_rfl,show 2*y*(2*y)=4*(y*y) by rw [show 4=2*2 by decide]; ac_rfl] at h
  have := Nat.mul_le_mul_right y lo
  have := Nat.mul_le_mul_right x lo
  rw [Nat.mul_comm y x] at this
  omega

theorem spread (x y r : ℕ)  :
    (x+2*r)*y ≤ x*(y+r) ∨ x ≤ 4*(y+r) := by
  by_cases e : 2*y ≤ x
  · left
    rw [Nat.add_mul,Nat.mul_add,show 2*r*y=2*y*r by ac_rfl]
    exact Nat.add_le_add_left (Nat.mul_le_mul_right _ e) _
  right
  omega

#print axioms scale
#print axioms twins
#print axioms product
#print axioms spread
end SumnerLowDegree.Run
