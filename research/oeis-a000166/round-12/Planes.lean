import Std
namespace QuadLift
def union (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n+1 => union f n ||| f n

theorem union_hit (f : Nat → Nat) (n x b : Nat) (hx : x < n)
    (hb : (f x).testBit b = true) : (union f n).testBit b = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [union, Nat.testBit_or, Bool.or_eq_true]
    by_cases h : x = n
    · exact Or.inr (h ▸ hb)
    · exact Or.inl (ih (by omega))

def spread (t width c : Nat) (src : List Nat) : List Nat :=
  (List.range t).map fun a =>
    union (fun x => (src.getD ((a + t - c*x%t)%t) 0) <<< (x*width)) t

theorem spread_hit (t width c x h b : Nat) (src : List Nat)
    (hx : x < t) (hh : h < t) (hb : (src.getD h 0).testBit b = true) :
    ((spread t width c src).getD ((c*x+h)%t) 0).testBit (x*width+b) = true := by
  have hu : (c*x+h)%t < t := Nat.mod_lt _ (by omega)
  have hd : ((c*x+h)%t + t - c*x%t)%t = h := by
    have hc := Nat.mod_lt (c*x) (show 0 < t by omega)
    rw [Nat.add_mod (c*x) h, Nat.mod_eq_of_lt hh]
    by_cases he : c*x%t + h < t
    · rw [Nat.mod_eq_of_lt he, show c*x%t+h+t-c*x%t = h+t by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hh]
    · rw [Nat.mod_eq_sub_mod (by omega : t ≤ c*x%t + h),
        Nat.mod_eq_of_lt (by omega : c*x%t+h-t < t),
        show c*x%t+h-t+t-c*x%t = h by omega, Nat.mod_eq_of_lt hh]
  unfold spread
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simpa using hu),
      List.getElem_map, List.getElem_range]
  simp only [Option.getD_some]
  apply union_hit _ _ x _ hx
  simp only [hd,Nat.testBit_shiftLeft,Nat.add_sub_cancel_left, hb, Bool.and_true,decide_eq_true_eq]
  omega

def planes (t a b c e : Nat) : List Nat :=
  let v := (List.range t).map (fun h => if h = 0 then 1 else 0)
  let w := spread t 1 e v
  let z := spread t t c w
  let y := spread t (t*t) b z
  spread t (t*(t*t)) a y

def select (t : Nat) (p : List Nat) (ok : Nat → Bool) :=
  union (fun h => if ok h then p.getD h 0 else 0) t

end QuadLift
