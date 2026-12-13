import Band
namespace SumnerLowDegree.Leaves
open SumnerLowDegree.Directed
theorem cost {b c d m : ℕ} (bal : (b=2*c+7 ∨ b=2*c+8)) (dc : d=b+c) (big : 111 ≤ d)
    (mn : m=(238*d-259)/120) : Test m b c 17 := by
  let u := m-17
  let x := u-(2*b-2)+1
  let y := 16*(u-b-(2*c-2))-33
  have a : u ≤ 4*x := by unfold x u; omega
  have g : 4*u ≤ y := by unfold y u; omega
  have pos : 0 < u := by unfold u; omega
  have p := Nat.mul_pos pos pos
  have h := Nat.mul_le_mul a g
  rw [show u*(4*u)=4*(u*u) by ac_rfl, Nat.mul_assoc] at h
  have le := Nat.mul_le_mul_right u (Nat.sub_le u 1)
  unfold Test
  change 2*b-2+17 ≤ m ∧ b+(2*c-2)+17+3 ≤ m ∧ 17*((u-1)*u) < 18*(x*y)
  exact ⟨by omega,by omega,by omega⟩
#print axioms cost
end SumnerLowDegree.Leaves
