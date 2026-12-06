import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.NormNum.Prime

namespace A240712.Round14
-- Nonzero distances between left slots or between right slots of different edges.
def distances : List ℕ := [18, 24, 30, 36, 42, 48, 54, 60, 66, 72, 84, 90, 96]

theorem noCollision (q : ℕ) (hp : q.Prime) (hq : 13 ≤ q) :
    ∀ k ∈ distances, ¬ q ∣ k := by
  by_cases h : q < 121
  · exact (by decide : ∀ r : Fin 121, r.val.Prime → 13 ≤ r.val →
        ∀ k ∈ distances, ¬ r.val ∣ k) ⟨q,h⟩ hp hq
  · intro k hk hd
    have bounds : ∀ v ∈ distances, 0 < v ∧ v < 121 := by decide
    have hb := bounds k hk
    have := Nat.le_of_dvd hb.1 hd
    omega

def pass23 (x j : ℕ) : Bool :=
  let y := 2*130182463-x-6*j
  [x,x+6,y,y+12].all fun z => z.gcd 223092870 == 1
set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
theorem void863 : ∀ i : Fin 863, ∀ j : Fin 4, pass23 (110343194+i.val) j.val = false := by decide
theorem endpoints : pass23 110343193 2 && pass23 110344057 3 = true := by decide

def center (n d x y : ℕ) : Prop :=
  x.Prime ∧ (x+d).Prime ∧ y.Prime ∧ (y+d).Prime ∧ x+d ≤ y ∧ x+y+d=2*n
instance (n d x y : ℕ) : Decidable (center n d x y) := by unfold center; infer_instance
set_option maxRecDepth 50000
set_option maxHeartbeats 0
theorem witness1 : center 6639326 6 83 13278563 := by norm_num [center] <;> omega
theorem witness2 : center 6639323 6 2687 13275953 := by norm_num [center] <;> omega
theorem witness3 : center 6639329 6 941 13277711 := by norm_num [center] <;> omega
theorem witness4 : center 6639326 12 29 13278611 := by norm_num [center] <;> omega
theorem witness5 : center 6639320 12 17 13278611 := by norm_num [center] <;> omega
theorem witness6 : center 6639332 12 41 13278611 := by norm_num [center] <;> omega
theorem witness7 : center 127885451 6 3323 255767573 := by norm_num [center] <;> omega
theorem witness8 : center 127885448 6 443 255770447 := by norm_num [center] <;> omega
theorem witness9 : center 127885454 6 311 255770591 := by norm_num [center] <;> omega
theorem witness10 : center 127885451 12 9521 255761369 := by norm_num [center] <;> omega
theorem witness11 : center 127885445 12 971 255769907 := by norm_num [center] <;> omega
theorem witness12 : center 127885457 12 1181 255769721 := by norm_num [center] <;> omega
#print axioms noCollision
#print axioms void863
#print axioms endpoints
#print axioms witness1
#print axioms witness2
#print axioms witness3
#print axioms witness4
#print axioms witness5
#print axioms witness6
#print axioms witness7
#print axioms witness8
#print axioms witness9
#print axioms witness10
#print axioms witness11
#print axioms witness12
end A240712.Round14
