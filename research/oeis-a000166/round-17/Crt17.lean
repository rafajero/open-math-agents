import Lift121

namespace A000166.Quad.R17
open QuadLift R13 R14 R15 R16

theorem coordinate11 (i j k l : ℕ) (hc : Candidate i j k l) (hp : special i j k l) :
    l % 11 = (2 + 5*i + 3*j + 4*k) % 11 := by
  have e := project121 i j k l hc hp
  have ee := congrArg (fun n : ℕ => n%11) e
  rw [Nat.mod_mod_of_dvd _ (by decide : 11 ∣ 55)] at ee
  omega

theorem inverse11 (p y : ℕ) :
    (4 * ((p+7560*y)%11) + 7*p)%11 = y%11 := by
  omega

def tag11 (r : Filter) (i j k l : ℕ) := 52921 * dot r i j k l % r.d

theorem tag11_mod (r : Filter) (hr : r.d ∣ 83160) (i j k l : ℕ) :
    tag11 r (i%7560) (j%7560) (k%7560) (l%7560) = tag11 r i j k l := by
  have h : dot r (i%7560) (j%7560) (k%7560) (l%7560) ≡ dot r i j k l [MOD 7560] := by
    unfold Nat.ModEq dot
    simp only [← Nat.add_assoc]
    exact reduceDot 7560 7560 _ _ _ _ _ _ _ _ (dvd_refl _)
  exact (h.mul_left' 52921).of_dvd (dvd_trans hr (by decide))

theorem crt11 (r : Filter) (hr : r.d ∣ 83160) (i j k l v : ℕ)
    (e : v ≡ dot r i j k l [MOD 11]) :
    (tag11 r i j k l+30240*v)%r.d = dot r i j k l % r.d := by
  have h := (e.mul_left' 30240).of_dvd (dvd_trans hr (by decide : 83160 ∣ 30240*11))
  unfold tag11
  rw [Nat.mod_add_mod,← Nat.ModEq]
  apply (h.add_left _).trans
  generalize dot r i j k l = n
  rw [show 52921*n+30240*n = n+83160*n by omega]
  unfold Nat.ModEq
  rw [Nat.add_mod,Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_left hr n),Nat.add_zero,Nat.mod_mod]

def lin3 (r : Filter) (x y z : ℕ) :=
  (r.a+5*r.e)*x + ((r.b+3*r.e)*y+(r.c+4*r.e)*z)

theorem lin3_eq (r : Filter) (i j k l : ℕ) (hc : Candidate i j k l) (hp : special i j k l) :
    2*r.e + lin3 r (i%11) (j%11) (k%11)%11 ≡ dot r i j k l [MOD 11] := by
  have hm : lin3 r (i%11) (j%11) (k%11) ≡ lin3 r i j k [MOD 11] := by
    unfold Nat.ModEq lin3
    simp only [Nat.add_mod,Nat.mul_mod,Nat.mod_mod]
  have hh : 2 + 5*i + 3*j + 4*k ≡ l [MOD 11] := (coordinate11 i j k l hc hp).symm
  apply (((Nat.mod_modEq _ 11).trans hm).add_left (2*r.e)).trans
  rw [show 2*r.e + lin3 r i j k =
    (r.a*i+r.b*j+r.c*k) + r.e*(2+5*i+3*j+4*k) by unfold lin3; ring]
  unfold dot
  simp only [← Nat.add_assoc]
  exact (hh.mul_left r.e).add_left _

def plane3 (r : Filter) :=
  let v := (List.range 11).map (fun h => if h = 0 then 1 else 0)
  let w := spread 11 1 (r.c+4*r.e) v
  let z := spread 11 11 (r.b+3*r.e) w
  spread 11 (11*11) (r.a+5*r.e) z

def pos3 (i j k : ℕ) := code 11 0 (i%11) (j%11) (k%11)

theorem plane3_hit (r : Filter) (i j k : ℕ) :
    ((plane3 r).getD (lin3 r (i%11) (j%11) (k%11)%11) 0).testBit (pos3 i j k) = true := by
  let v : List ℕ := (List.range 11).map (fun h => if h = 0 then 1 else 0)
  have v0 : (v.getD 0 0).testBit 0 = true := by decide
  have h1 := spread_hit 11 1 (r.c+4*r.e) (k%11) 0 0 v (Nat.mod_lt _ (by decide)) (by decide) v0
  have h2 := spread_hit 11 11 (r.b+3*r.e) (j%11) _ _ _ (Nat.mod_lt _ (by decide))
    (Nat.mod_lt _ (by decide)) h1
  have h3 := spread_hit 11 (11*11) (r.a+5*r.e) (i%11) _ _ _ (Nat.mod_lt _ (by decide))
    (Nat.mod_lt _ (by decide)) h2
  simp only [Nat.add_zero,Nat.mul_one,Nat.add_mod_mod] at h3
  simpa only [pos3,code,Nat.zero_mul,Nat.zero_add,lin3,plane3] using h3

def part (r : Filter) (x : ℕ) :=
  select 11 (plane3 r) (fun h => r.keep.testBit ((x+30240*(2*r.e+h))%r.d))

theorem part_hit (r : Filter) (hr : r.d ∣ 83160 ∧ Sound 83160 r)
    (i j k l : ℕ) (hc : Candidate i j k l) (hp : special i j k l) :
    (part r (tag11 r i j k l)).testBit (pos3 i j k) = true := by
  have e := crt11 r hr.1 i j k l _ (lin3_eq r i j k l hc hp)
  have hs := hr.2 _ _ _ _ hc
  unfold Filter.test at hs
  rw [reduceDot 83160 _ _ _ _ _ _ _ _ _ hr.1] at hs
  unfold part select
  apply union_hit _ _ (lin3 r (i%11) (j%11) (k%11)%11) _ (Nat.mod_lt _ (by decide))
  simp only [e,dot,← Nat.add_assoc,hs,if_true]
  exact plane3_hit r i j k

end A000166.Quad.R17
