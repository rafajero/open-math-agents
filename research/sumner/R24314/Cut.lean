import Directed
namespace SumnerLowDegree.Directed

theorem prodLow (x y z w : ℕ) (hx : z ≤ x) (hy : 8*x ≤ y)
    (eq : 8*x+y=8*z+w) : z*w ≤ x*y := by
  let r := x-z
  have xz : x=z+r := by unfold r; omega
  have wy : w=y+8*r := by unfold r; omega
  have low := Nat.mul_le_mul_right r (show 8*z ≤ y by omega)
  rw [wy,Nat.mul_add,show z*(8*r)=8*z*r by ac_rfl,xz,Nat.add_mul,Nat.mul_comm r y]
  omega

theorem prodHigh (x y z w : ℕ) (hy : w ≤ y) (hx : y ≤ 8*x)
    (eq : 8*x+y=8*z+w) : z*w ≤ x*y := by
  let r := z-x
  have zx : z=x+r := by unfold r; omega
  have yw : y=w+8*r := by unfold r; omega
  have high := Nat.mul_le_mul_left r (show w ≤ 8*x by omega)
  rw [zx,Nat.add_mul,yw,Nat.mul_add,show x*(8*r)=r*(8*x) by ac_rfl]
  omega

set_option maxHeartbeats 1200000 in
theorem cost {b c : ℕ} (ord : c ≤ b) (bal : b ≤ 2*c+5)
    (big : 84 ≤ b+c ∨ (78 ≤ b+c ∧ b=c)) :
    Test ((252*(b+c)-259)/127) b c 17 := by
  let d := b+c
  let m := (252*d-259)/127
  let u := m-17
  let x := u-(2*b-2)+1
  let y := 16*(u-b-(2*c-2))-33
  have large : 78 ≤ d := by unfold d; omega
  have eqd : d=b+c := rfl
  have low : 252*d ≤ 127*u+2544 := by unfold u m; omega
  have hu : 135 ≤ u := by unfold u m; omega
  have e1 : x+2*b=u+3 := by unfold x; omega
  have e2 : y+16*d+16*c+1=16*u := by unfold y; omega
  have mn : m=u+17 := by unfold u m; omega
  unfold Test
  change 2*b-2+17 ≤ m ∧ b+(2*c-2)+17+3 ≤ m ∧ 17*((u-1)*u) < 18*(x*y)
  refine ⟨by omega, by omega, ?_⟩
  have pos : 0 < (u-1)*u := Nat.mul_pos (by omega) (by omega)
  by_cases h : y ≤ 8*x ∨ b=c
  · let z := u-d+3
    let w := 16*u-24*d-1
    have cmp : z*w ≤ x*y := by
      rcases h with h|h
      · apply prodHigh <;> (try unfold z) <;> (try unfold w) <;> omega
      have zx : z=x := by unfold z; omega
      have wy : w=y := by unfold w; omega
      rw [zx,wy]
    have a : 60*u ≤ 135*z := by
      by_cases s : d ≤ 80
      · have es : d=78 ∨ d=79 ∨ d=80 := by omega
        rcases es with es|es|es <;> unfold z u m <;> rw [es] <;> decide
      unfold z; omega
    have g : 287*(u-1) ≤ 134*w := by
      by_cases s : d ≤ 80
      · unfold w u m; omega
      unfold w; omega
    have l := Nat.mul_le_mul g a
    rw [Nat.mul_mul_mul_comm 287 _ 60 _,Nat.mul_mul_mul_comm 134 _ 135 _,Nat.mul_comm w z] at l
    omega
  let z := 3*u-4*d-1
  let w := 48*u-64*d+77
  have cmp : z*w ≤ (3*x)*(3*y) := by
    apply prodLow <;> (try unfold z) <;> (try unfold w) <;> omega
  have a : 104*u ≤ 147*z := by
    by_cases s : d ≤ 86
    · have es : d=84 ∨ d=85 ∨ d=86 := by omega
      rcases es with es|es|es <;> unfold z u m <;> rw [es] <;> decide
    unfold z; omega
  have g : 1757*(u-1) ≤ 146*w := by
    by_cases s : d ≤ 86
    · have es : d=84 ∨ d=85 ∨ d=86 := by omega
      rcases es with es|es|es <;> unfold w u m <;> rw [es] <;> decide
    unfold w; omega
  have l := Nat.mul_le_mul g a
  rw [Nat.mul_mul_mul_comm 1757 _ 104 _,Nat.mul_mul_mul_comm 146 _ 147 _,Nat.mul_comm w z] at l
  rw [Nat.mul_mul_mul_comm 3 _ 3 _] at cmp
  omega

#print axioms prodLow
#print axioms prodHigh
#print axioms cost
end SumnerLowDegree.Directed
