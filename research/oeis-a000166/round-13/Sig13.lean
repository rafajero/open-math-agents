import Prefix13
namespace A000166.Quad.R13
open QuadLift
def flags (M t base : ℕ) (r : Filter) : ℕ :=
  union (fun h => if r.keep.testBit ((base+M*h)%r.d) then 1 <<< h else 0) t

def phaseMask (t : ℕ) (r : Filter) (s : ℕ) :=
  select t (tab r t) (fun h => s.testBit h)

theorem reuse {M t a b c d i j k l x y z w s : ℕ} (r : Filter)
    (hx : x < t) (hy : y < t) (hz : z < t) (hw : w < t)
    (ei : a+M*x = i%(M*t)) (ej : b+M*y = j%(M*t))
    (ek : c+M*z = k%(M*t)) (el : d+M*w = l%(M*t))
    (hv : r.d ∣ M*t ∧ Sound (M*t) r) (hc : Candidate i j k l)
    (hs : flags M t (dot r a b c d) r = s) :
    (phaseMask t r s).testBit (code t x y z w) = true := by
  subst s
  have hd := ((Nat.mod_modEq (dot r x y z w) t).mul_left' M).of_dvd hv.1
  have eq : dot r a b c d + M * dot r x y z w =
      r.a*(i%(M*t)) + r.b*(j%(M*t)) + r.c*(k%(M*t)) + r.e*(l%(M*t)) := by
    rw [← ei,← ej,← ek,← el]; unfold dot; ring
  have h := hv.2 i j k l hc
  unfold Filter.test at h
  rw [← eq, ← (Nat.ModEq.refl (dot r a b c d) |>.add hd)] at h
  have hh : dot r x y z w%t < t := Nat.mod_lt _ (by omega)
  have ht : (flags M t (dot r a b c d) r).testBit (dot r x y z w%t) = true := by
    unfold flags
    apply union_hit _ _ _ _ hh
    simp [h,Nat.shiftLeft_eq]
  unfold phaseMask select
  apply union_hit _ _ _ _ hh
  simp only [ht,if_true]
  exact tab_hit r t x y z w hx hy hz hw
end A000166.Quad.R13
