import Tables16

namespace A000166.Quad.R17
open QuadLift R13 R14 R15 R16

def signs (M t : ℕ) (r : Filter) (x : ℕ) :=
  storeWords 1 (fun h => if r.keep.testBit ((x+M*h)%r.d) then 1 else 0) t

theorem signs_bit (M t : ℕ) (r : Filter) (x h : ℕ) (hh : h < t) :
    (signs M t r x).testBit h = r.keep.testBit ((x+M*h)%r.d) := by
  have e := congrArg (fun v : ℕ => v.testBit 0)
    (fetch_eq 1 (fun h => if r.keep.testBit ((x+M*h)%r.d) then 1 else 0) t h hh)
  simp [fetch] at e
  unfold signs
  rw [e]
  cases r.keep.testBit ((x+M*h)%r.d) <;> decide

abbrev Pair17 := ℕ × ℕ
def small (M t : ℕ) (r : Filter) : Pair17 :=
  (storeWords t (signs M t r) r.d,
   storeWords (t^4) (fun s => select t (tab r t) s.testBit) (2^t))

def readSmall (t : ℕ) (r : Filter) (v : Pair17) (x : ℕ) :=
  fetch (t^4) v.2 (fetch t v.1 (x%r.d))

theorem readBit (M t : ℕ) (r : Filter) (x j : ℕ) (hd : 0 < r.d) (hj : j < t^4) :
    (readSmall t r (small M t r) x).testBit j =
      (select t (tab r t) (fun h => r.keep.testBit ((x+M*h)%r.d))).testBit j := by
  unfold readSmall small
  dsimp only
  rw [fetch_eq _ _ _ _ (Nat.mod_lt _ hd),fetch_eq _ _ _ _ (Nat.mod_lt _ (by positivity)),
    Nat.testBit_mod_two_pow,decide_eq_true hj,Bool.true_and]
  congr 1
  unfold select
  apply congrUnion
  intro i hi
  rw [Nat.testBit_mod_two_pow,decide_eq_true hi,Bool.true_and,signs_bit _ _ _ _ _ hi,
    Nat.mod_add_mod]

def stream (t a b c d : ℕ) : List (Filter × Pair17) → ℕ → ℕ
  | [], v => v
  | (r,z) :: rs, v => if v = 0 then 0 else
    stream t a b c d rs (v &&& readSmall t r z (dot r a b c d))

def rows (M t : ℕ) (rs : List Filter) := rs.map (fun r => (r,small M t r))

theorem streamBit (M t a b c d j : ℕ) (hp : 0 < M*t) (hj : j < t^4)
    (rs : List Filter) (hv : valid (M*t) rs) (u v : ℕ) (he : u.testBit j = v.testBit j) :
    (stream t a b c d (rows M t rs) u).testBit j =
    (mask M t a b c d (pack t rs) v).testBit j := by
  induction rs generalizing u v with
  | nil => exact he
  | cons r rs ih =>
    have eu : stream t a b c d (rows M t (r::rs)) u =
        stream t a b c d (rows M t rs) (u &&& readSmall t r (small M t r) (dot r a b c d)) := by
      by_cases hu : u = 0
      · cases rs <;> simp [rows,stream,hu]
      · simp only [rows,List.map_cons,stream,if_neg hu]
    have ev : mask M t a b c d (pack t (r::rs)) v =
        mask M t a b c d (pack t rs) (v &&& child M t a b c d (r,tab r t)) := by
      by_cases hv' : v = 0
      · cases rs <;> simp [pack,mask,hv']
      · simp only [pack,List.map_cons,mask,if_neg hv']
    rw [eu,ev]
    apply ih (fun s hs => hv s (List.mem_cons_of_mem _ hs))
    have hd := Nat.pos_of_dvd_of_pos (hv r (by simp)).1 hp
    rw [Nat.testBit_and,Nat.testBit_and,he,readBit M t r _ _ hd hj]
    rfl

def visit (M t : ℕ) (ts : List (Filter × Pair17)) (q : Check4) (a b c d : ℕ) :=
  walkBits (fun n =>
    let u := decode4 t n
    q (a+M*u.1) (b+M*u.2.1) (c+M*u.2.2.1) (d+M*u.2.2.2))
    (t^4) ((stream t a b c d ts (2^(t^4)-1)) % 2^(t^4))

theorem visit_eq (M t : ℕ) (hp : 0 < M*t) (rs : List Filter) (hv : valid (M*t) rs)
    (q : Check4) : visit M t (rows M t rs) q =
    fun a b c d => checkChildren M t a b c d (pack t rs) q := by
  funext a b c d
  unfold visit checkChildren
  congr 1
  apply Nat.eq_of_testBit_eq
  intro j
  rw [Nat.testBit_mod_two_pow,Nat.testBit_mod_two_pow]
  by_cases h : j < t^4
  · rw [streamBit M t a b c d j hp h rs hv _ (2^(t^4)-1) rfl]
  · simp only [decide_eq_false h,Bool.false_and]
end A000166.Quad.R17
