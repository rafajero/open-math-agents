import Blocks
namespace A000166.Quad.R15
open R13 R14 QuadLift

def layer (r : Filter) (s : Bool) (a b c d : ℕ) :=
  select 5 (tab r 5) (fun h => r.keep.testBit ((dot r a b c d+36*h)%r.d) == s)

theorem layer_hit (r : Filter) (hr : r.d ∣ 180) (s : Bool)
    (a b c d x y z w : ℕ) (hx : x < 5) (hy : y < 5) (hz : z < 5) (hw : w < 5)
    (hs : r.test (a+36*x) (b+36*y) (c+36*z) (d+36*w) = s) :
    (layer r s a b c d).testBit (code 5 x y z w) = true := by
  have h := ((Nat.mod_modEq (dot r x y z w) 5).mul_left' 36).of_dvd hr
  have e : dot r a b c d + 36 * dot r x y z w =
      r.a*(a+36*x)+r.b*(b+36*y)+r.c*(c+36*z)+r.e*(d+36*w) := by
    unfold dot
    ring
  unfold Filter.test at hs
  rw [← e, ← (Nat.ModEq.refl (dot r a b c d) |>.add h)] at hs
  unfold layer select
  apply union_hit _ _ (dot r x y z w%5) _ (Nat.mod_lt _ (by decide))
  simp only [hs,beq_self_eq_true,if_true]
  exact tab_hit r 5 x y z w hx hy hz hw

def s11 : Filter := ⟨4,2,1,4,5,0x12⟩
def s37 : Filter := ⟨5,14,11,7,18,0xe26e⟩
def s41 : Filter := ⟨2,19,11,13,20,0xd3343⟩

def signsMask (a b c d : ℕ) :=
  let col := fun r b' => layer r b' a b c d
  let both := fun i j k => col s11 i &&& col s37 j &&& col s41 k
  both false false false ||| both false true true |||
    both true false true ||| both true true false

theorem signsMask_hit (a b c d x y z w : ℕ)
    (hx : x < 5) (hy : y < 5) (hz : z < 5) (hw : w < 5)
    (hs : pass9 (a+36*x) (b+36*y) (c+36*z) (d+36*w) = true) :
    (signsMask a b c d).testBit (code 5 x y z w) = true := by
  let f := fun r : Filter => r.test (a+36*x) (b+36*y) (c+36*z) (d+36*w)
  change (!((f s11 ^^ f s37) ^^ f s41)) = true at hs
  have H (r : Filter) (hr : r.d ∣ 180) :=
    layer_hit r hr (f r) a b c d x y z w hx hy hz hw rfl
  have i := H s11 (by decide)
  have j := H s37 (by decide)
  have k := H s41 (by decide)
  simp only [signsMask,Nat.testBit_or,Nat.testBit_and]
  cases hi : f s11 <;> cases hj : f s37 <;> cases hk : f s41 <;>
    simp only [hi,hj,hk] at i j k hs <;> simp [i,j,k] at hs ⊢

def fused (a b c d : ℕ) :=
  let v := mask 36 5 a b c d (pack 5 rules180) (signsMask a b c d)
  walkBits (fun n =>
    let u := decode4 5 n
    run dest 180 tail15 (a+36*u.1) (b+36*u.2.1) (c+36*u.2.2.1) (d+36*u.2.2.2))
    (5^4) (v % 2^(5^4))

theorem closeFused (h : covers 36 (fun a b c d => fused a b c d = true)) :
    FrontCover := by
  have ht : covers 180 (fun a b c d => run dest 180 tail15 a b c d = true) := by
    intro i j k l hc
    obtain ⟨x,hx,y,hy,z,hz,w,hw,ei,ej,ek,el⟩ := quad_lift 36 5 i j k l (by decide) (by decide)
    obtain ⟨hb,he⟩ := code_correct hx hy hz hw
    have h9 := (reach180Nine i j k l hc).2
    change pass9 (i%(36*5)) (j%(36*5)) (k%(36*5)) (l%(36*5)) = true at h9
    rw [← ei,← ej,← ek,← el] at h9
    have hit := mask_hit hx hy hz hw ei ej ek el hc rules180 ok180 _
      (signsMask_hit _ _ _ _ _ _ _ _ hx hy hz hw h9)
    have hh := h i j k l hc
    unfold fused at hh
    have ht := visitBit _ _ _ (Nat.mod_lt _ (by positivity)) hh (code 5 x y z w)
      (by simp only [Nat.testBit_mod_two_pow,hb,decide_true,Bool.true_and,hit])
    change run dest 180 tail15 (i%(36*5)) (j%(36*5)) (k%(36*5)) (l%(36*5)) = true
    simpa only [he,ei,ej,ek,el] using ht
  intro i j k l hc
  simpa only [dest,List.contains_eq_mem,decide_eq_true_eq] using
    propagate dest good15 ht i j k l hc

end A000166.Quad.R15
