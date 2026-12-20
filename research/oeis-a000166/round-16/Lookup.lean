import Words

namespace A000166.Quad.R16
open QuadLift R13 R14 R15

def planesAt (r : Filter) (off len s : ℕ) :=
  union (fun h => if s.testBit h then (tab r 7).getD (off+h) 0 else 0) len

def lookup7 (r : Filter) (cut base : ℕ) :=
  let s := fetch 7 (storeWords 7 (signature r) r.d) (base%r.d)
  let low := fetch 2401 (storeWords 2401 (planesAt r 0 cut) (2^cut)) (s%2^cut)
  let high := fetch 2401 (storeWords 2401 (planesAt r cut (7-cut)) (2^(7-cut))) (s >>> cut)
  low ||| high

theorem splitUnion (f : ℕ → ℕ) (a b : ℕ) :
    union f (a+b) = union f a ||| union (fun i => f (a+i)) b := by
  induction b with
  | zero => simp [union]
  | succ b ih => rw [Nat.add_succ,union,ih,union,Nat.or_assoc]

theorem congrUnion (f g : ℕ → ℕ) (n : ℕ) (h : ∀ i < n, f i = g i) :
    union f n = union g n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [union,ih (fun i hi => h i (by omega)),h n (by omega)]

theorem selection (r : Filter) (cut base : ℕ) (hc : cut ≤ 7) :
    select 7 (tab r 7) (fun h => r.keep.testBit ((base+180*h)%r.d)) =
    planesAt r 0 cut (signature r (base%r.d) % 2^cut) |||
    planesAt r cut (7-cut) (signature r (base%r.d) >>> cut) := by
  unfold select planesAt
  rw [← Nat.add_sub_of_le hc,splitUnion]
  simp only [Nat.add_sub_of_le hc]
  congr 1
  · apply congrUnion
    intro i hi
    rw [Nat.testBit_mod_two_pow,decide_eq_true hi,Bool.true_and,
      sig_bit _ _ _ (by omega),Nat.mod_add_mod,Nat.zero_add]
  · apply congrUnion
    intro i hi
    rw [Nat.testBit_shiftRight,sig_bit _ _ _ (by omega),Nat.mod_add_mod]

theorem lookupBit (r : Filter) (cut base j : ℕ) (hc : cut ≤ 7) (hd : 0 < r.d)
    (hj : j < 2401) :
    (lookup7 r cut base).testBit j =
      (select 7 (tab r 7) (fun h => r.keep.testBit ((base+180*h)%r.d))).testBit j := by
  unfold lookup7
  have hlt : signature r (base%r.d) < 2^7 := sig_bound _ _
  rw [fetch_eq _ _ _ _ (Nat.mod_lt _ hd),Nat.mod_eq_of_lt hlt]
  dsimp only
  have hs : signature r (base%r.d) >>> cut < 2^(7-cut) := by
    rw [Nat.shiftRight_eq_div_pow,Nat.div_lt_iff_lt_mul (by positivity),← pow_add,
      Nat.sub_add_cancel hc]
    exact sig_bound _ _
  rw [selection _ cut _ hc, fetch_eq _ _ _ _ (Nat.mod_lt _ (by positivity)),
    fetch_eq _ _ _ _ hs]
  simp only [Nat.testBit_or,Nat.testBit_mod_two_pow,decide_eq_true hj,Bool.true_and]

def quick (cut a b c d : ℕ) : List Filter → ℕ → ℕ
  | [], v => v
  | r :: rs, v => if v = 0 then 0 else
    quick cut a b c d rs (v &&& lookup7 r cut (dot r a b c d))

theorem quickBit (cut a b c d j : ℕ) (hc : cut ≤ 7) (hj : j < 2401)
    (rs : List Filter) (hv : valid 1260 rs) (u v : ℕ) (he : u.testBit j = v.testBit j) :
    (quick cut a b c d rs u).testBit j =
    (mask 180 7 a b c d (pack 7 rs) v).testBit j := by
  induction rs generalizing u v with
  | nil => exact he
  | cons r rs ih =>
    have eu : quick cut a b c d (r::rs) u =
        quick cut a b c d rs (u &&& lookup7 r cut (dot r a b c d)) := by
      by_cases hu : u = 0
      · cases rs <;> simp [quick,hu]
      · rw [quick,if_neg hu]
    have ev : mask 180 7 a b c d (pack 7 (r::rs)) v =
        mask 180 7 a b c d (pack 7 rs) (v &&& child 180 7 a b c d (r,tab r 7)) := by
      by_cases hv' : v = 0
      · cases rs <;> simp [pack,mask,hv']
      · simp only [pack,List.map_cons,mask,if_neg hv']
    rw [eu,ev]
    apply ih (fun s hs => hv s (List.mem_cons_of_mem _ hs))
    have hd := Nat.pos_of_dvd_of_pos (hv r (by simp)).1 (by decide)
    rw [Nat.testBit_and,Nat.testBit_and,he,lookupBit r _ _ _ hc hd hj]
    rfl

end A000166.Quad.R16
