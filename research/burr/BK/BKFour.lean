import BKThreshold
namespace BurrP1.Twin.Spine.Prior
set_option maxHeartbeats 2500000

theorem fourIff {b t G p q z : ℕ} (zg : z≤G) (pt : p≤t) (used : q<p)
    (mt : t≤4*G) :
    Check b t G p q z 4 ↔
      b+5*z≤14*t+16*G+3*p+6*q+41 ∨ b+5*z=14*t+16*G+3*p+6*q+43 ∨
      b+5*z=14*t+16*G+3*p+6*q+44 := by
  rw [oneTest zg pt used (by decide)]
  let S := (2*b+8*t+4*G+14-2*z)/3
  have lo : 2*b+8*t+4*G+12≤3*S+2*z := by unfold S;omega
  have hi : 3*S+2*z≤2*b+8*t+4*G+14 := by unfold S;omega
  have mid : Test b t G p q z 4 ↔ 4*b+4*t<5*S+4*G+2*p+4*q+8 := by
    change t+b<S+p+1 ∨ (4-1)*(b+t+G-p-1-S) <
      b+t+G-p-1-S+(t+q+2+(S+1)/2)-(p-q)+(4*G-t) ↔ _
    clear_value S
    by_cases over : t+b<S+p+1
    · exact iff_of_true (.inl over) (by omega)
    rw [or_iff_right over]
    have := show p-q+q=p by omega
    omega
  rw [mid]
  clear_value S
  clear * - lo hi
  constructor
  · intro e
    by_contra h
    have : b+5*z=14*t+16*G+3*p+6*q+42 ∨
        14*t+16*G+3*p+6*q+45≤b+5*z := by omega
    rcases this with a|a
    · have : S+4*z=12*t+12*G+4*q+2*p+32 := by omega
      omega
    by_cases d3 : b+5*z=14*t+16*G+3*p+6*q+45
    · have : S+4*z=12*t+12*G+4*q+2*p+34 := by omega
      omega
    by_cases d4 : b+5*z=14*t+16*G+3*p+6*q+46
    · have : S+4*z=12*t+12*G+4*q+2*p+35 := by omega
      omega
    omega
  rintro (a|a|a)
  · omega
  · have : 12*t+12*G+4*q+2*p+33≤S+4*z := by omega
    omega
  have : 12*t+12*G+4*q+2*p+34≤S+4*z := by omega
  omega
#print axioms fourIff
end BurrP1.Twin.Spine.Prior
