import Quad
import Planes
namespace A000166.Quad
open QuadLift

def code (t x y z w : ℕ) := x*(t*(t*t)) + (y*(t*t) + (z*t + w))

def dot (r : Filter) (i j k l : ℕ) := r.a*i + (r.b*j + (r.c*k + r.e*l))
def tab (r : Filter) (t : ℕ) := planes t r.a r.b r.c r.e

theorem tab_hit (r : Filter) (t x y z w : ℕ)
    (hx : x < t) (hy : y < t) (hz : z < t) (hw : w < t) :
    ((tab r t).getD (dot r x y z w % t) 0).testBit (code t x y z w) = true := by
  have ht : 0 < t := by omega
  let v := (List.range t).map (fun h => if h = 0 then 1 else 0)
  have h0 : (v.getD 0 0).testBit 0 = true := by
    unfold v
    rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem (by simpa using ht),
      List.getElem_map,List.getElem_range]
    decide
  have h1 := spread_hit t 1 r.e w 0 0 v hw ht h0
  simp only [Nat.add_zero,Nat.mul_one] at h1
  have h2 := spread_hit t t r.c z _ _ _ hz (Nat.mod_lt _ ht) h1
  have h3 := spread_hit t (t*t) r.b y _ _ _ hy (Nat.mod_lt _ ht) h2
  have h4 := spread_hit t (t*(t*t)) r.a x _ _ _ hx (Nat.mod_lt _ ht) h3
  simp only [Nat.add_mod_mod] at h4
  exact h4

abbrev Entry := Filter × List ℕ

def pack (t : ℕ) (rs : List Filter) : List Entry :=
  rs.map (fun r => (r,tab r t))

def child (M t i j k l : ℕ) (p : Entry) :=
  let r := p.1
  let base := dot r i j k l
  select t p.2 (fun h => r.keep.testBit ((base+M*h)%r.d))

def mask (M t i j k l : ℕ) : List Entry → ℕ → ℕ
  | [], v => v
  | p :: ps, v =>
    if v = 0 then 0 else mask M t i j k l ps (v &&& child M t i j k l p)

def valid (N : ℕ) (rs : List Filter) : Prop :=
  ∀ r ∈ rs, r.d ∣ N ∧ Sound N r

theorem child_hit {i j k l a b c d x y z w M t : ℕ} (r : Filter)
    (hx : x < t) (hy : y < t) (hz : z < t) (hw : w < t)
    (ei : a+M*x = i%(M*t)) (ej : b+M*y = j%(M*t))
    (ek : c+M*z = k%(M*t)) (el : d+M*w = l%(M*t))
    (hv : r.d ∣ M*t ∧ Sound (M*t) r) (hc : Candidate i j k l) :
    (child M t a b c d (r,tab r t)).testBit (code t x y z w) = true := by
  have hd := ((Nat.mod_modEq (dot r x y z w) t).mul_left' M).of_dvd hv.1
  have eq : dot r a b c d + M * dot r x y z w =
      r.a*(i%(M*t)) + r.b*(j%(M*t)) + r.c*(k%(M*t)) + r.e*(l%(M*t)) := by
    rw [← ei,← ej,← ek,← el]; unfold dot; ring
  have h := hv.2 i j k l hc
  unfold Filter.test at h
  rw [← eq, ← (Nat.ModEq.refl (dot r a b c d) |>.add hd)] at h
  unfold child select
  apply union_hit _ _ (dot r x y z w%t) _ (Nat.mod_lt _ (by omega))
  simp only [h, if_true]
  exact tab_hit r t x y z w hx hy hz hw

theorem mask_hit {i j k l a b c d x y z w M t : ℕ}
    (hx : x < t) (hy : y < t) (hz : z < t) (hw : w < t)
    (ei : a+M*x = i%(M*t)) (ej : b+M*y = j%(M*t))
    (ek : c+M*z = k%(M*t)) (el : d+M*w = l%(M*t))
    (hc : Candidate i j k l) (rs : List Filter) (hv : valid (M*t) rs)
    (v : ℕ) (hb : v.testBit (code t x y z w) = true) :
    (mask M t a b c d (pack t rs) v).testBit (code t x y z w) = true := by
  induction rs generalizing v with
  | nil => exact hb
  | cons r rs ih =>
    have hn : v ≠ 0 := by intro h; simp [h] at hb
    simp only [pack,List.map_cons,mask,if_neg hn]
    apply ih (fun s hs => hv s (by simp [hs]))
    rw [Nat.testBit_and,hb,child_hit r hx hy hz hw ei ej ek el (hv r (by simp)) hc]
    rfl
end A000166.Quad
