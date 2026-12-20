import Shared
namespace A000166.Quad.R17
open QuadLift R13 R14 R15 R16

theorem crt_coeff : 52921%7560 = 1 ∧ 52921%11 = 0 ∧ 30240%7560 = 0 ∧ 30240%11 = 1 := by decide

theorem decodeChinese (a b c d x y z w : ℕ)
    (hx : x < 11) (hy : y < 11) (hz : z < 11) (hw : w < 11) :
    let f := fun p q => (4*((p+7560*q)%11)+7*p)%11
    decode4 11 (code 11 (f a x) (f b y) (f c z) (f d w)) = (x,y,z,w) := by
  simp only [inverse11,Nat.mod_eq_of_lt hx,Nat.mod_eq_of_lt hy,Nat.mod_eq_of_lt hz,
    Nat.mod_eq_of_lt hw]
  exact (code_correct hx hy hz hw).2

def sparseCheck (ks : List Item) (m : ℕ) :=
  walkBits (fun n => ks.any (fun u => ! (part (rf u.1) u.2).testBit n)) 1331 (m % 2^1331)

theorem skipSparse (i j k l : ℕ) (hc : Candidate i j k l) (hp : special i j k l)
    (a b : List Item) (hs : sparseCheck b (inter a (2^1331-1)) = true)
    (ha : ∀ u ∈ a, matches11 (i%7560) (j%7560) (k%7560) (l%7560) u)
    (hb : ∀ u ∈ b, matches11 (i%7560) (j%7560) (k%7560) (l%7560) u) : False := by
  have hlt : pos3 i j k < 1331 := by unfold pos3 code; omega
  have h0 : (2^1331-1:ℕ).testBit (pos3 i j k) = true := by
    rw [Nat.testBit_two_pow_sub_one]; exact decide_eq_true hlt
  have e := inter_hit i j k l hc hp a ha _ h0
  unfold sparseCheck at hs
  have v := visitBit _ _ _ (Nat.mod_lt _ (by positivity)) hs (pos3 i j k)
    (by rw [Nat.testBit_mod_two_pow,decide_eq_true hlt,Bool.true_and,e])
  obtain ⟨u,hu,h⟩ := List.any_eq_true.mp v
  have es := inter_hit i j k l hc hp [u] (by simpa using hb u hu) _ h0
  simp only [inter,Nat.testBit_and,h0,Bool.true_and] at es
  simp [es] at h

theorem noDiagonal11 (i j k l : ℕ) (hc : Candidate i j k l) (hp : special i j k l)
    (e : i%11 = j%11 ∧ i%11 = k%11 ∧ i%11 = l%11) : False := by
  have h := coordinate11 _ _ _ _ hc hp
  omega
end A000166.Quad.R17
