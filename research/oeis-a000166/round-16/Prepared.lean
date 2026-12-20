import Fast

namespace A000166.Quad.R16
open R13 R14 R15

abbrev Tables := ℕ × ℕ × ℕ

def prepare (r : Filter) : Tables :=
  (storeWords 7 (signature r) r.d,storeWords 2401 (planesAt r 0 3) 8,
    storeWords 2401 (planesAt r 3 4) 16)

def useRow (r : Filter) (t : Tables) (x : ℕ) :=
  let s := fetch 7 t.1 (x%r.d)
  fetch 2401 t.2.1 (s%8) ||| fetch 2401 t.2.2 (s >>> 3)

def scan (a b c d : ℕ) : List (Filter × Tables) → ℕ → ℕ
  | [], v => v
  | (r,t)::rs, v => if v = 0 then 0 else
    scan a b c d rs (v &&& useRow r t (dot r a b c d))

theorem scanEq (a b c d : ℕ) (rs : List Filter) (v : ℕ) :
    scan a b c d (rs.map (fun r => (r,prepare r))) v = quick 3 a b c d rs v := by
  induction rs generalizing v with
  | nil => rfl
  | cons r rs ih =>
    rw [List.map_cons,scan,quick,ih]
    rfl

def check180 (ts : List (Filter × Tables)) (a b c d : ℕ) :=
  walkBits (fun n =>
    let u := decode4 7 n
    run dest 1260 path14 (a+180*u.1) (b+180*u.2.1) (c+180*u.2.2.1) (d+180*u.2.2.2))
    2401 ((scan a b c d ts (2^2401-1)) % 2^2401)

def preparedBlock (ts : List (Filter × Tables)) (a b c d : ℕ) :=
  checkChildren 36 5 a b c d (pack 5 rules180) (gated (check180 ts))

theorem preparedEq (ts : List (Filter × Tables))
    (he : ts = rules1260.map (fun r => (r,prepare r))) :
    preparedBlock ts = block := by
  subst ts
  have e : check180 (rules1260.map (fun r => (r,prepare r))) = fast180 3 := by
    funext a b c d
    unfold check180 fast180
    rw [scanEq]
  rw [← fastEq 3 (by decide)]
  unfold preparedBlock fastBlock
  rw [e]

end A000166.Quad.R16
