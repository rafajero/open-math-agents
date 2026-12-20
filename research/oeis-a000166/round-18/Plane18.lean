import Full18
namespace A000166.Quad.R18
open QuadLift R13 R14 R15 R16 R17

def forbidden (s t : ℕ) (ps : List ℕ) :=
  storeWords 1 (fun h =>
    let m := s &&& ps.getD h 0
    if m &&& t = m then 0 else 1) 11

def active (ok : ℕ → Bool) := storeWords 1 (fun h => if ok h then 1 else 0) 11

theorem bit_flag (p : ℕ → Bool) (i : ℕ) (hi : i < 11) :
    (active p).testBit i = p i := by
  have e := congrArg (fun m : ℕ => m.testBit 0)
    (fetch_eq 1 (fun h => if p h then 1 else 0) 11 i hi)
  simp [fetch] at e
  unfold active
  rw [e]
  cases p i <;> decide

theorem selector_sound (s t : ℕ) (ps : List ℕ) (ok : ℕ → Bool)
    (h : active ok &&& forbidden s t ps = 0) :
    within s (select 11 ps ok) t := by
  apply planes_safe
  intro a ha hx
  have e := congrArg (fun m : ℕ => m.testBit a) h
  simp only [Nat.testBit_and,bit_flag ok a ha,hx,Bool.true_and,Nat.zero_testBit] at e
  by_contra hn
  have ht := congrArg (fun m : ℕ => m.testBit 0)
    (fetch_eq 1 (fun j => if (s &&& ps.getD j 0) &&& t = s &&& ps.getD j 0 then 0 else 1) 11 a ha)
  simp only [within] at hn
  unfold forbidden at e
  simp [fetch] at ht
  have hx1 := ht.symm.trans e
  simp only [List.getD_eq_getElem?_getD] at hn
  rw [if_neg hn] at hx1
  exact Bool.noConfusion hx1
end A000166.Quad.R18
