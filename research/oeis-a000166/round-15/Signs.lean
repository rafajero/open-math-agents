import Nine
import Quad
namespace A000166.Quad.R15

def sign (b : Bool) : ℤ := if b then 1 else -1

theorem readSign (q g t α β γ δ bits : ℕ) [NeZero q]
    (hg : (g : ZMod q)^t = 1)
    (hα : (g : ZMod q)^α = 25) (hβ : (g : ZMod q)^β = 49)
    (hγ : (g : ZMod q)^γ = 169) (hδ : (g : ZMod q)^δ = 289)
    (tab : ∀ e : Fin t, jacobiSym (3 * ((g : ZMod q)^e.val).val - (8:ℤ)) q =
      sign (bits.testBit e.val))
    (i j k l m : ℕ) (ht : 0 < t)
    (hm : m+8 = 3*(25^i * 49^j * 169^k * 289^l)) :
    jacobiSym m q = sign (bits.testBit ((α*i+β*j+γ*k+δ*l)%t)) := by
  let e := α*i+β*j+γ*k+δ*l
  refine Eq.trans ?_ (tab ⟨e%t, Nat.mod_lt _ ht⟩)
  apply jacobiSym.mod_left'
  apply (ZMod.intCast_eq_intCast_iff' _ _ _).mp
  change ((m:ℤ):ZMod q) = ((3 * (((g:ZMod q)^(e%t)).val:ℤ) - 8:ℤ):ZMod q)
  push_cast
  rw [ZMod.natCast_zmod_val, ← pow_eq_pow_mod e hg]
  have h := congrArg (fun x : ℕ => (x:ZMod q)) hm
  dsimp only [e]
  push_cast at h
  rw [pow_add,pow_add,pow_add,pow_mul,pow_mul,pow_mul,pow_mul,hα,hβ,hγ,hδ]
  exact eq_sub_of_add_eq h

def pass9 (i j k l : ℕ) : Bool :=
  !(((0x12:ℕ).testBit ((4*i+2*j+1*k+4*l)%5) ^^
  (0xe26e:ℕ).testBit ((5*i+14*j+11*k+7*l)%18)) ^^
  (0xd3343:ℕ).testBit ((2*i+19*j+11*k+13*l)%20))

theorem parity (a b c : Bool) (h : sign a * sign b * sign c = -1) :
    (!((a ^^ b) ^^ c)) = true := by
  cases a <;> cases b <;> cases c <;> simp [sign] at *

set_option maxHeartbeats 2000000 in
theorem nineValid (i j k l : ℕ) (hc : Candidate i j k l) : pass9 i j k l = true := by
  let u := 5^i * 7^j * 13^k * 17^l
  have hu : Odd u := (((Odd.pow (n:=i) (by decide : Odd 5)).mul
    (Odd.pow (n:=j) (by decide : Odd 7))).mul (Odd.pow (n:=k) (by decide : Odd 13))).mul
    (Odd.pow (n:=l) (by decide : Odd 17))
  have he : u^2 = 25^i * 49^j * 169^k * 289^l := by
    dsimp [u]
    simp only [mul_pow, ← pow_mul]
    rw [Nat.mul_comm i 2,Nat.mul_comm j 2,Nat.mul_comm k 2,Nat.mul_comm l 2,
      pow_mul,pow_mul,pow_mul,pow_mul]
    rfl
  obtain ⟨a,hn,_,hs⟩ := hc
  rw [← he] at hn hs
  have h8 := oddSq8 u hu
  let m := 3*u^2-8
  have hm : m+8=3*u^2 := by unfold m; omega
  have r := offsetNine u a m hu hm hs
  rw [he] at hm
  rw [readSign 11 4 5 4 2 1 4 0x12
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) i j k l m (by decide) hm] at r
  rw [readSign 37 4 18 5 14 11 7 0xe26e
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) i j k l m (by decide) hm] at r
  rw [readSign 41 36 20 2 19 11 13 0xd3343
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) i j k l m (by decide) hm] at r
  exact parity _ _ _ r

theorem reduceDot (M t a b c d i j k l : ℕ) (h : t ∣ M) :
    (a*(i%M)+b*(j%M)+c*(k%M)+d*(l%M))%t = (a*i+b*j+c*k+d*l)%t := by
  simp only [Nat.add_mod _ _ t, Nat.mul_mod _ _ t, Nat.mod_mod_of_dvd _ h, Nat.mod_mod]

theorem passMod (M i j k l : ℕ) (h : 180 ∣ M) :
    pass9 (i%M) (j%M) (k%M) (l%M) = pass9 i j k l := by
  unfold pass9
  rw [reduceDot M 5 _ _ _ _ _ _ _ _ (dvd_trans (by decide) h),
      reduceDot M 18 _ _ _ _ _ _ _ _ (dvd_trans (by decide) h),
      reduceDot M 20 _ _ _ _ _ _ _ _ (dvd_trans (by decide) h)]

end A000166.Quad.R15
