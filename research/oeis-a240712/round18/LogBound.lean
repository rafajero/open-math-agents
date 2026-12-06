import Shared
import Mathlib.NumberTheory.Chebyshev
import Mathlib.Tactic.Linarith
namespace A240712.Round18
open Round15 Round17
noncomputable section

def height (b : ℕ) := 2*index b
def target (b : ℕ) := index (b+period (height b) (height b-2))

theorem unbounded (K : ℕ) : K < target (K+1) := by unfold target index; omega

theorem logarithmic (b p q : ℕ) (hs : p+q=2*target b) (hq : q.Prime) :
    Real.log ((target b : ℝ)/232792561) / (Real.log 4+4) - 1 ≤ p := by
  let H := height b
  let L := Nat.lcmUpto H
  have hH : 2≤H := by dsimp [H,height,index]; omega
  have hn : 0<target b := by unfold target index; omega
  have hL : 0<L := Nat.lcmUpto_pos _
  have divides {u : ℕ} (hp : 0<u) (hu : u≤H) : u ∣ L := by
    exact Finset.dvd_lcm (f:=id) (Finset.mem_Icc.mpr ⟨hp,hu⟩)
  have pd : period H (H-2) ∣ L := by
    apply Finset.lcm_dvd
    intro a ha
    have := Finset.mem_range.mp ha
    exact divides (by omega) (Nat.sub_le _ _)
  have hP := Nat.le_of_dvd hL pd
  have hHL := Nat.le_of_dvd hL (divides (by omega : 0<H) le_rfl)
  have bound : target b ≤ 232792561*L := by
    change index (b+period H (H-2)) ≤ _
    change 2*index b ≤ L at hHL
    unfold index at *; omega
  have hlow : H ≤ p+1 := by
    by_contra h
    have block := lcm_block (b:=b) (A:=H-2) (by change H-2+1<H; omega) 0 p (by omega)
    have heq : 2*target b-p=q := by omega
    apply block
    simpa only [Nat.zero_add,Nat.one_mul,← heq,target,H,height] using hq
  have castBound : (target b:ℝ) ≤ 232792561*(L:ℝ) := by exact_mod_cast bound
  have quotBound : (target b:ℝ)/232792561 ≤ L := by linarith
  have logBound := Real.log_le_log (show 0<(target b:ℝ)/232792561 by positivity) quotBound
  have cheb := Chebyshev.psi_le_const_mul_self (x:=(H:ℝ)) (by positivity)
  rw [Chebyshev.psi_eq_log_lcmUpto] at cheb
  have coef : 0<Real.log 4+4 := by have := Real.log_nonneg (by norm_num : (1:ℝ)≤4); linarith
  have hu : (H:ℝ) ≤ (p:ℝ)+1 := by exact_mod_cast hlow
  have total : Real.log ((target b:ℝ)/232792561) ≤ ((p:ℝ)+1)*(Real.log 4+4) := by
    calc
      _ ≤ Real.log L := logBound
      _ ≤ (Real.log 4+4)*(H:ℝ) := cheb
      _ ≤ _ := by rw [mul_comm ((p:ℝ)+1)]; exact mul_le_mul_of_nonneg_left hu coef.le
  have := (div_le_iff₀ coef).mpr total
  linarith

#print axioms logarithmic
#print axioms unbounded
end
end A240712.Round18
