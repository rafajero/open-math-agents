import Plan
import Packed
namespace A000166.Quad
open QuadLift
deriving instance DecidableEq for Filter

def data11 : List Entry := eval% pack 11 rs55440

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem data_eq : data11 = pack 11 rs55440 := by decide +kernel

def sieve (a b c d : ℕ) :=
  mask 5040 11 a b c d data11 (2^14641-1)

theorem retained {i j k l : ℕ} (hc : Candidate i j k l) :
    ∃ x < 11, ∃ y < 11, ∃ z < 11, ∃ w < 11,
      i%5040 + 5040*x = i%55440 ∧ j%5040 + 5040*y = j%55440 ∧
      k%5040 + 5040*z = k%55440 ∧ l%5040 + 5040*w = l%55440 ∧
      (sieve (i%5040) (j%5040) (k%5040) (l%5040)).testBit (code 11 x y z w) = true := by
  obtain ⟨x,hx,y,hy,z,hz,w,hw,ei,ej,ek,el⟩ := quad_lift 5040 11 i j k l (by decide) (by decide)
  refine ⟨x,hx,y,hy,z,hz,w,hw,ei,ej,ek,el,?_⟩
  rw [sieve,data_eq]
  apply mask_hit hx hy hz hw ei ej ek el hc rs55440
  · intro r hr
    refine ⟨?_,good55440 r hr⟩
    have h : ∀ s ∈ rs55440, s.d ∣ 55440 := by decide +kernel
    exact h r hr
  · have he : code 11 x y z w < 14641 := by unfold code; omega
    rw [Nat.testBit_two_pow_sub_one]; exact decide_eq_true he

theorem zero_excludes {i j k l : ℕ}
    (h : sieve (i%5040) (j%5040) (k%5040) (l%5040) = 0) : ¬ Candidate i j k l := by
  intro hc
  obtain ⟨x,_,y,_,z,_,w,_,_,_,_,_,hb⟩ := retained hc
  simp [h] at hb

set_option maxHeartbeats 0 in
theorem pilot_zero : sieve 2625 3630 2145 2836 = 0 := by decide +kernel
end A000166.Quad
