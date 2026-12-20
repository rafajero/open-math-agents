import Result17
import Census17
namespace A000166.Quad.R18
open QuadLift R13 R14 R15 R16 R17

def within (s v t : ℕ) := ((s &&& v) &&& t) = s &&& v

theorem within_bit {s v t j : ℕ} (h : within s v t)
    (hs : s.testBit j = true) (hv : v.testBit j = true) : t.testBit j = true := by
  have b := congrArg (fun x : ℕ => x.testBit j) h
  simpa only [Nat.testBit_and,hs,hv,Bool.true_and] using b

theorem within_of_sub {s v t : ℕ} (h : v &&& t = v) : within s v t := by
  unfold within
  rw [Nat.and_assoc,h]

theorem planes_safe (s t n : ℕ) (ps : List ℕ) (ok : ℕ → Bool)
    (h : ∀ a < n, ok a = true → within s (ps.getD a 0) t) :
    within s (select n ps ok) t := by
  unfold within select
  apply Nat.eq_of_testBit_eq
  intro j
  simp only [Nat.testBit_and]
  by_cases hs : s.testBit j = true
  · simp only [hs,Bool.true_and]
    induction n with
    | zero => simp [union]
    | succ n ih =>
      have hj := ih (fun a ha => h a (by omega))
      rw [union,Nat.testBit_or]
      by_cases he : ok n = true
      · rw [if_pos he]
        by_cases hb : (ps.getD n 0).testBit j = true
        · simp [within_bit (h n (by omega) he) hs hb]
        · rw [Bool.eq_false_iff.mpr hb,Bool.or_false]; exact hj
      · simpa [he] using hj
  · simp [hs]

abbrev Masks := Item → ℕ
def drive (v t : Masks) : List Item → ℕ → Bool
  | [], s => s == 0
  | u::us, s => (((s &&& v u) &&& t u) == (s &&& v u)) && drive v t us (s &&& t u)

theorem drive_false (v t : Masks) (us : List Item) (s j : ℕ)
    (hv : ∀ u ∈ us, (v u).testBit j = true) (hs : s.testBit j = true)
    (h : drive v t us s = true) : False := by
  induction us generalizing s with
  | nil =>
    simp only [drive,beq_iff_eq] at h
    simp [h] at hs
  | cons u us ih =>
    simp only [drive,Bool.and_eq_true,beq_iff_eq] at h
    have ht := within_bit (s:=s) (v:=v u) (t:=t u) h.1 hs (hv u (by simp))
    exact ih _ (fun a ha => hv a (List.mem_cons_of_mem _ ha)) (by rw [Nat.testBit_and,hs,ht]; rfl) h.2

def real3 (a b c d : ℕ) (u : Item) := part (rf u.1) (tag11 (rf u.1) a b c d)
def ref3 (u : Item) := part (rf u.1) u.2

theorem exclude3 (i j k l : ℕ) (hc : Candidate i j k l) (hp : special i j k l)
    (us : List Item)
    (h : drive (real3 (i%7560) (j%7560) (k%7560) (l%7560)) ref3 us (2^1331-1) = true) :
    False := by
  apply drive_false _ _ us _ (pos3 i j k) _ _ h
  · intro u _
    have hr : rf u.1 ∈ data83160.map RuleData.out := List.getElem_mem _
    have hv := verified 83160 _ valid83160 _ hr
    unfold real3
    rw [tag11_mod _ hv.1]
    exact part_hit _ hv i j k l hc hp
  · rw [Nat.testBit_two_pow_sub_one]
    apply decide_eq_true
    unfold pos3 code
    omega
end A000166.Quad.R18
