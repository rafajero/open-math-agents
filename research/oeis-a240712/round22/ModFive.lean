import Chains
namespace A240712.Round22
open Round21
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def num (r : Nat) := if r=1 ∨ r=4 then 37 else 17
def den (r : Nat) := if r=1 ∨ r=4 then 10 else 5
def cap (r : Nat) := if r=1 ∨ r=4 then 27 else if r=0 then 13 else 20
def forbidden (x : Nat) : Nat := #[1,0,8,4,2][x%5]!
def clear (r x u v : Nat) : Bool :=
  (u &&& forbidden x == 0) && (v &&& forbidden (x+10-2*r) == 0)
theorem phase_test : ∀ r x : Fin 5, ∀ u v : Fin 16,
    clear r x u v = true ↔ (∀ i : Fin 4,
    (u.val.testBit i = true → (x.val+6*i.val)%5 ≠ 0) ∧
    (v.val.testBit i = true → (x.val+6*i.val)%5 ≠ (2*r.val)%5)) := by
  decide +kernel
def p0 : Array Nat := #[0, 0, 2, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 7, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 12, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 2, 0, 12, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5, 0, 0, 0, 10, 0, 0, 5, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 8, 0, 3, 0, 13, 0, 0, 0, 0, 0, 0, 0, 3, 0, 8, 0, 0, 8, 0, 0, 0, 0, 0, 0, 8, 0, 3, 3, 13, 0, 3, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 13, 3, 0, 13, 0, 0, 0, 0, 1, 0, 11, 0, 0, 0, 0, 1, 0, 1, 1, 0, 0, 0, 0, 0, 1, 0, 11, 0, 0, 0, 0, 11, 1, 11, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 0, 0, 0, 9, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 0, 0, 0, 9, 0, 0, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def p1 : Array Nat := #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6, 0, 0, 0, 1, 0, 0, 0, 11, 0, 1, 0, 16, 0, 21, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 0, 0, 0, 14, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 9, 0, 0, 0, 19, 0, 9, 14, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 12, 2, 7, 0, 22, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 17, 0, 3, 3, 27, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 12, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 15, 0, 0, 0, 0, 0, 0, 0, 20, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 0, 0, 0, 5, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 13, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 13, 0, 0, 0, 0, 8, 0, 0, 0, 18, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 8, 0, 0, 23, 0, 0, 0]
def p2 : Array Nat := #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 7, 0, 2, 0, 12, 0, 7, 0, 17, 0, 2, 0, 0, 0, 12, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 7, 0, 2, 0, 0, 0, 2, 0, 0, 0, 12, 0, 0, 0, 2, 0, 2, 0, 17, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5, 10, 0, 5, 10, 15, 0, 0, 0, 0, 0, 5, 0, 0, 0, 0, 15, 0, 0, 0, 0, 0, 0, 0, 0, 10, 0, 0, 0, 15, 0, 5, 10, 0, 0, 0, 0, 0, 0, 5, 0, 0, 0, 0, 0, 0, 0, 5, 20, 0, 0, 0, 0, 0, 0, 3, 0, 13, 0, 3, 0, 13, 0, 8, 0, 0, 0, 0, 3, 3, 0, 3, 0, 13, 3, 8, 0, 18, 3, 18, 0, 0, 13, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 11, 6, 6, 16, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 11, 0, 0, 0, 0, 11, 0, 11, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 9, 0, 0, 0, 9, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 0, 0, 0, 9, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 14, 0, 0, 0, 19, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 9, 0, 0, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def p3 : Array Nat := #[0, 0, 0, 0, 0, 0, 0, 0, 9, 0, 4, 0, 14, 0, 9, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 0, 9, 0, 9, 0, 19, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 2, 0, 0, 2, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 12, 0, 0, 7, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 12, 0, 2, 12, 17, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 17, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5, 5, 5, 0, 5, 0, 15, 0, 10, 0, 20, 0, 10, 0, 0, 10, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5, 5, 0, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 0, 0, 15, 0, 0, 15, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 3, 8, 3, 18, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 13, 0, 13, 0, 0, 0, 0, 0, 0, 0, 3, 13, 0, 0, 0, 0, 3, 0, 8, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 13, 3, 18, 0, 0, 0, 0, 0, 0, 11, 0, 0, 0, 11, 0, 0, 0, 6, 0, 0, 1, 0, 0, 0, 0, 6, 0, 0, 0, 11, 0, 0, 1, 16, 0, 0, 11, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def p4 : Array Nat := #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 12, 0, 17, 0, 0, 0, 0, 0, 2, 0, 0, 0, 12, 0, 0, 0, 7, 0, 3, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 22, 0, 27, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 0, 0, 0, 5, 0, 15, 20, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 8, 0, 0, 8, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 13, 0, 3, 3, 23, 0, 13, 0, 0, 18, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 16, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 21, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6, 11, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 9, 0, 0, 0, 4, 0, 0, 0, 14, 0, 0, 0, 0, 0, 0, 9, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 14, 0, 0, 0, 0, 0, 0, 0, 4, 0, 0, 19, 0, 0, 0]
def potential5 (r s : Nat) := (#[p0,p1,p2,p3,p4][r]!)[s]!
def src (x u v : Nat) := 64*x+source u v
def dst (x u v : Nat) := 64*((x+1)%5)+dest u v
def EdgeBound (r x : Nat) := ∀ u v : Fin 16, clear r x u v = true → tag u v < 32 →
    den r*tag u v + potential5 r (src x u v) ≤ num r + potential5 r (dst x u v)

private theorem edge0_0 : EdgeBound 0 0 := by unfold EdgeBound; decide +kernel
private theorem edge0_1 : EdgeBound 0 1 := by unfold EdgeBound; decide +kernel
private theorem edge0_2 : EdgeBound 0 2 := by unfold EdgeBound; decide +kernel
private theorem edge0_3 : EdgeBound 0 3 := by unfold EdgeBound; decide +kernel
private theorem edge0_4 : EdgeBound 0 4 := by unfold EdgeBound; decide +kernel
theorem phase0 (j : Fin 5) : EdgeBound 0 j := by
  have hj := j.isLt
  match h : j.val with
  | 0 => exact edge0_0
  | 1 => exact edge0_1
  | 2 => exact edge0_2
  | 3 => exact edge0_3
  | 4 => exact edge0_4
  | k+5 => omega
private theorem edge1_0 : EdgeBound 1 0 := by unfold EdgeBound; decide +kernel
private theorem edge1_1 : EdgeBound 1 1 := by unfold EdgeBound; decide +kernel
private theorem edge1_2 : EdgeBound 1 2 := by unfold EdgeBound; decide +kernel
private theorem edge1_3 : EdgeBound 1 3 := by unfold EdgeBound; decide +kernel
private theorem edge1_4 : EdgeBound 1 4 := by unfold EdgeBound; decide +kernel
theorem phase1 (j : Fin 5) : EdgeBound 1 j := by
  have hj := j.isLt
  match h : j.val with
  | 0 => exact edge1_0
  | 1 => exact edge1_1
  | 2 => exact edge1_2
  | 3 => exact edge1_3
  | 4 => exact edge1_4
  | k+5 => omega
private theorem edge2_0 : EdgeBound 2 0 := by unfold EdgeBound; decide +kernel
private theorem edge2_1 : EdgeBound 2 1 := by unfold EdgeBound; decide +kernel
private theorem edge2_2 : EdgeBound 2 2 := by unfold EdgeBound; decide +kernel
private theorem edge2_3 : EdgeBound 2 3 := by unfold EdgeBound; decide +kernel
private theorem edge2_4 : EdgeBound 2 4 := by unfold EdgeBound; decide +kernel
theorem phase2 (j : Fin 5) : EdgeBound 2 j := by
  have hj := j.isLt
  match h : j.val with
  | 0 => exact edge2_0
  | 1 => exact edge2_1
  | 2 => exact edge2_2
  | 3 => exact edge2_3
  | 4 => exact edge2_4
  | k+5 => omega
private theorem edge3_0 : EdgeBound 3 0 := by unfold EdgeBound; decide +kernel
private theorem edge3_1 : EdgeBound 3 1 := by unfold EdgeBound; decide +kernel
private theorem edge3_2 : EdgeBound 3 2 := by unfold EdgeBound; decide +kernel
private theorem edge3_3 : EdgeBound 3 3 := by unfold EdgeBound; decide +kernel
private theorem edge3_4 : EdgeBound 3 4 := by unfold EdgeBound; decide +kernel
theorem phase3 (j : Fin 5) : EdgeBound 3 j := by
  have hj := j.isLt
  match h : j.val with
  | 0 => exact edge3_0
  | 1 => exact edge3_1
  | 2 => exact edge3_2
  | 3 => exact edge3_3
  | 4 => exact edge3_4
  | k+5 => omega
private theorem edge4_0 : EdgeBound 4 0 := by unfold EdgeBound; decide +kernel
private theorem edge4_1 : EdgeBound 4 1 := by unfold EdgeBound; decide +kernel
private theorem edge4_2 : EdgeBound 4 2 := by unfold EdgeBound; decide +kernel
private theorem edge4_3 : EdgeBound 4 3 := by unfold EdgeBound; decide +kernel
private theorem edge4_4 : EdgeBound 4 4 := by unfold EdgeBound; decide +kernel
theorem phase4 (j : Fin 5) : EdgeBound 4 j := by
  have hj := j.isLt
  match h : j.val with
  | 0 => exact edge4_0
  | 1 => exact edge4_1
  | 2 => exact edge4_2
  | 3 => exact edge4_3
  | 4 => exact edge4_4
  | k+5 => omega





theorem edges (j : Fin 5) : ∀ x : Fin 5, EdgeBound j x := by
  have hj := j.isLt
  match h : j.val with
  | 0 => exact phase0
  | 1 => exact phase1
  | 2 => exact phase2
  | 3 => exact phase3
  | 4 => exact phase4
  | k+5 => omega
private theorem cap_0 : ∀ s : Fin 320, potential5 0 s ≤ cap 0 := by decide +kernel
private theorem cap_1 : ∀ s : Fin 320, potential5 1 s ≤ cap 1 := by decide +kernel
private theorem cap_2 : ∀ s : Fin 320, potential5 2 s ≤ cap 2 := by decide +kernel
private theorem cap_3 : ∀ s : Fin 320, potential5 3 s ≤ cap 3 := by decide +kernel
private theorem cap_4 : ∀ s : Fin 320, potential5 4 s ≤ cap 4 := by decide +kernel
theorem caps (j : Fin 5) : ∀ s : Fin 320, potential5 j s ≤ cap j := by
  have hj := j.isLt
  match h : j.val with
  | 0 => exact cap_0
  | 1 => exact cap_1
  | 2 => exact cap_2
  | 3 => exact cap_3
  | 4 => exact cap_4
  | k+5 => omega
inductive Walk5 (r : Fin 5) : Nat → Nat → Nat → Nat → Prop where
  | empty (j : Fin 320) : Walk5 r j j 0 0
  | step {s L W} (x : Fin 5) (u v : Fin 16) (c : clear r x u v=true) (h : tag u v<32)
      (prev : Walk5 r s (src x u v) L W) :
      Walk5 r s (dst x u v) (L+1) (W+tag u v)
theorem telescope5 {r s t L W} (h : Walk5 r s t L W) :
    den r*W+potential5 r s ≤ num r*L+potential5 r t := by
  induction h with
  | empty => simp
  | step x u v c h _ ih =>
    have bound := edges r x u v c h
    simp only [Nat.mul_add,Nat.mul_one]
    omega
theorem finite5 {r s L W} (t : Fin 320) (h : Walk5 r s t L W) :
    den r*W ≤ num r*L+cap r := by
  have A := telescope5 h
  have B := caps r t
  omega
theorem closed5 {r s L W} (h : Walk5 r s s L W) : den r*W ≤ num r*L := by
  have A := telescope5 h
  omega
theorem sharp0 : Walk5 0 6 6 10 34 := by
  apply Walk5.step (x := 4) (u := 13) (v := 1) (by decide) (by decide)
  apply Walk5.step (x := 3) (u := 11) (v := 2) (by decide) (by decide)
  apply Walk5.step (x := 2) (u := 7) (v := 4) (by decide) (by decide)
  apply Walk5.step (x := 1) (u := 15) (v := 9) (by decide) (by decide)
  apply Walk5.step (x := 0) (u := 14) (v := 2) (by decide) (by decide)
  apply Walk5.step (x := 4) (u := 13) (v := 4) (by decide) (by decide)
  apply Walk5.step (x := 3) (u := 11) (v := 9) (by decide) (by decide)
  apply Walk5.step (x := 2) (u := 7) (v := 2) (by decide) (by decide)
  apply Walk5.step (x := 1) (u := 15) (v := 4) (by decide) (by decide)
  apply Walk5.step (x := 0) (u := 14) (v := 8) (by decide) (by decide)
  exact Walk5.empty 6
theorem sharp1 : Walk5 1 14 14 10 37 := by
  apply Walk5.step (x := 4) (u := 12) (v := 3) (by decide) (by decide)
  apply Walk5.step (x := 3) (u := 9) (v := 6) (by decide) (by decide)
  apply Walk5.step (x := 2) (u := 3) (v := 12) (by decide) (by decide)
  apply Walk5.step (x := 1) (u := 7) (v := 9) (by decide) (by decide)
  apply Walk5.step (x := 0) (u := 14) (v := 2) (by decide) (by decide)
  apply Walk5.step (x := 4) (u := 13) (v := 4) (by decide) (by decide)
  apply Walk5.step (x := 3) (u := 11) (v := 9) (by decide) (by decide)
  apply Walk5.step (x := 2) (u := 7) (v := 2) (by decide) (by decide)
  apply Walk5.step (x := 1) (u := 15) (v := 4) (by decide) (by decide)
  apply Walk5.step (x := 0) (u := 14) (v := 9) (by decide) (by decide)
  exact Walk5.empty 14
theorem sharp2 : Walk5 2 305 305 10 34 := by
  apply Walk5.step (x := 3) (u := 2) (v := 13) (by decide) (by decide)
  apply Walk5.step (x := 2) (u := 4) (v := 11) (by decide) (by decide)
  apply Walk5.step (x := 1) (u := 9) (v := 7) (by decide) (by decide)
  apply Walk5.step (x := 0) (u := 2) (v := 15) (by decide) (by decide)
  apply Walk5.step (x := 4) (u := 4) (v := 14) (by decide) (by decide)
  apply Walk5.step (x := 3) (u := 8) (v := 13) (by decide) (by decide)
  apply Walk5.step (x := 2) (u := 1) (v := 11) (by decide) (by decide)
  apply Walk5.step (x := 1) (u := 2) (v := 7) (by decide) (by decide)
  apply Walk5.step (x := 0) (u := 4) (v := 15) (by decide) (by decide)
  apply Walk5.step (x := 4) (u := 9) (v := 14) (by decide) (by decide)
  exact Walk5.empty 305
theorem sharp3 : Walk5 3 42 42 10 34 := by
  apply Walk5.step (x := 4) (u := 4) (v := 11) (by decide) (by decide)
  apply Walk5.step (x := 3) (u := 9) (v := 7) (by decide) (by decide)
  apply Walk5.step (x := 2) (u := 2) (v := 15) (by decide) (by decide)
  apply Walk5.step (x := 1) (u := 4) (v := 14) (by decide) (by decide)
  apply Walk5.step (x := 0) (u := 8) (v := 13) (by decide) (by decide)
  apply Walk5.step (x := 4) (u := 1) (v := 11) (by decide) (by decide)
  apply Walk5.step (x := 3) (u := 2) (v := 7) (by decide) (by decide)
  apply Walk5.step (x := 2) (u := 4) (v := 15) (by decide) (by decide)
  apply Walk5.step (x := 1) (u := 9) (v := 14) (by decide) (by decide)
  apply Walk5.step (x := 0) (u := 2) (v := 13) (by decide) (by decide)
  exact Walk5.empty 42
theorem sharp4 : Walk5 4 28 28 10 37 := by
  apply Walk5.step (x := 4) (u := 9) (v := 7) (by decide) (by decide)
  apply Walk5.step (x := 3) (u := 2) (v := 14) (by decide) (by decide)
  apply Walk5.step (x := 2) (u := 4) (v := 13) (by decide) (by decide)
  apply Walk5.step (x := 1) (u := 9) (v := 11) (by decide) (by decide)
  apply Walk5.step (x := 0) (u := 2) (v := 7) (by decide) (by decide)
  apply Walk5.step (x := 4) (u := 4) (v := 15) (by decide) (by decide)
  apply Walk5.step (x := 3) (u := 9) (v := 14) (by decide) (by decide)
  apply Walk5.step (x := 2) (u := 3) (v := 12) (by decide) (by decide)
  apply Walk5.step (x := 1) (u := 6) (v := 9) (by decide) (by decide)
  apply Walk5.step (x := 0) (u := 12) (v := 3) (by decide) (by decide)
  exact Walk5.empty 28
#print axioms phase_test
#print axioms finite5
#print axioms closed5
#print axioms sharp0
#print axioms sharp1
#print axioms sharp2
#print axioms sharp3
#print axioms sharp4
end A240712.Round22
