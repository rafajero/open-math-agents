import Small
import Deep
import Mixed
import Testblock
import Late
import Regular

namespace A000166.Quad.R15
open R13 R14

def here (M i j k l : ℕ) (q : Check4) :=
  q (i%M) (j%M) (k%M) (l%M) = true

theorem oneStep {M t i j k l : ℕ} (rs : List Filter) (hm : 0 < M) (ht : 0 < t)
    (hv : valid (M*t) rs) (q : Check4) (hc : Candidate i j k l)
    (h : here M i j k l (fun a b c d => checkChildren M t a b c d (pack t rs) q)) :
    here (M*t) i j k l q := by
  obtain ⟨x,hx,y,hy,z,hz,w,hw,ei,ej,ek,el⟩ := quad_lift M t i j k l hm ht
  obtain ⟨hb,he⟩ := code_correct hx hy hz hw
  have hit := mask_hit hx hy hz hw ei ej ek el hc rs hv (2^(t^4)-1)
    (by rw [Nat.testBit_two_pow_sub_one]; exact decide_eq_true hb)
  unfold here checkChildren at h
  have hg := visitBit _ _ _ (Nat.mod_lt _ (by positivity)) h (code t x y z w)
    (by simp [Nat.testBit_mod_two_pow,hb,hit])
  simpa only [here,he,ei,ej,ek,el] using hg

theorem onePath {M N i j k l : ℕ} {path : List Step} (g : Good M path N)
    (hc : Candidate i j k l) (h : here M i j k l (run dest M path)) :
    here N i j k l dest := by
  induction g with
  | done => exact h
  | @step M t rs rest N hm ht hv tail ih =>
    exact ih (oneStep rs hm ht hv (run dest (M*t) rest) hc h)

theorem exclude180 {i j k l : ℕ} (hc : Candidate i j k l)
    (h : here 180 i j k l (run dest 180 tail15)) : False := by
  apply front_excludes i j k l _ hc
  simpa only [here,dest,List.contains_eq_mem,decide_eq_true_eq] using onePath good15 hc h

theorem excludeBlock {i j k l : ℕ} (hc : Candidate i j k l)
    (h : here 36 i j k l block) : False := by
  apply exclude180 hc
  have hv := oneStep (M:=36) (t:=5) rules180 (by decide) (by decide) ok180
    (gated (run dest 180 tail15)) hc h
  change here 180 i j k l (gated (run dest 180 tail15)) at hv
  simpa only [here,gated,(reach180Nine i j k l hc).2,if_true] using hv

theorem excludeFused {i j k l : ℕ} (hc : Candidate i j k l)
    (h : here 36 i j k l fused) : False := by
  apply exclude180 hc
  obtain ⟨x,hx,y,hy,z,hz,w,hw,ei,ej,ek,el⟩ := quad_lift 36 5 i j k l (by decide) (by decide)
  obtain ⟨hb,he⟩ := code_correct hx hy hz hw
  have h9 := (reach180Nine i j k l hc).2
  change pass9 (i%(36*5)) (j%(36*5)) (k%(36*5)) (l%(36*5)) = true at h9
  rw [← ei,← ej,← ek,← el] at h9
  have hit := mask_hit hx hy hz hw ei ej ek el hc rules180 ok180 _
    (signsMask_hit _ _ _ _ _ _ _ _ hx hy hz hw h9)
  have hh := h
  unfold here fused at hh
  have ht := visitBit _ _ _ (Nat.mod_lt _ (by positivity)) hh (code 5 x y z w)
    (by simp only [Nat.testBit_mod_two_pow,hb,decide_true,Bool.true_and,hit])
  change run dest 180 tail15 (i%(36*5)) (j%(36*5)) (k%(36*5)) (l%(36*5)) = true
  simpa only [he,ei,ej,ek,el] using ht

theorem avoid12 (i j k l : ℕ) (hc : Candidate i j k l) :
    (i%12,j%12,k%12,l%12) ∉ prefixes := by
  intro hm
  apply excludeFused hc
  exact oneStep (M:=12) (t:=3) rules36 (by decide) (by decide) ok36 fused hc
    (point_get check12 prefixes small_ok (i%12) (j%12) (k%12) (l%12) hm)

def done36 : List Point4 := (14,8,30,32) :: (psMixed ++ psDeep)

theorem glue (q : Check4) (a b c d : ℕ) (s t : List Point4) (h : q a b c d = true)
    (hs : s.all (atPoint q) = true) (ht : t.all (atPoint q) = true) :
    ((a,b,c,d)::(s++t)).all (atPoint q) = true := by
  simp only [List.all_cons,List.all_append,hs,ht,Bool.and_true]
  exact h

theorem done36_ok : done36.all (atPoint block) = true :=
  glue block 14 8 30 32 psMixed psDeep testblock okMixed okDeep

theorem avoid36 (i j k l : ℕ) (hc : Candidate i j k l) :
    (i%36,j%36,k%36,l%36) ∉ done36 := by
  intro hm
  exact excludeBlock hc (point_get block done36 done36_ok (i%36) (j%36) (k%36) (l%36) hm)

def extra := psRegular ++ psLate

theorem noExtra (a b c d : ℕ) (h : (a,b,c,d) ∈ extra) : empty11 a b c d := by
  rcases List.mem_append.mp h with hr | hl
  · exact batchEmpty psRegular okRegular a b c d hr
  · exact batchEmpty psLate okLate a b c d hl

def survivors (a b c d : ℕ) : Prop :=
  (a%12,b%12,c%12,d%12) ∉ prefixes ∧ (a%36,b%36,c%36,d%36) ∉ done36

def Rest15 := ∀ a b c d : ℕ, a < 7560 → b < 7560 → c < 7560 → d < 7560 →
    at7560 a b c d → pass9 a b c d = true → survivors a b c d →
    (a,b,c,d) ∉ listed → (a,b,c,d) ∉ tested → (a,b,c,d) ∉ extra → empty11 a b c d

theorem finish15 (e : Rest15) : FrontCover := by
  let P : Region := fun a b c d => a < 7560 ∧ b < 7560 ∧ c < 7560 ∧ d < 7560 ∧
    filtered at7560 a b c d ∧ survivors a b c d
  have hp : covers 7560 P := by
    intro i j k l hc
    refine ⟨Nat.mod_lt _ (by decide),Nat.mod_lt _ (by decide),Nat.mod_lt _ (by decide),
      Nat.mod_lt _ (by decide),reach7560Nine i j k l hc,?_⟩
    simp only [survivors,Nat.mod_mod_of_dvd _ (by decide : 12 ∣ 7560),
      Nat.mod_mod_of_dvd _ (by decide : 36 ∣ 7560)]
    exact ⟨avoid12 i j k l hc,avoid36 i j k l hc⟩
  have hs : ∀ a b c d, P a b c d → checkChildren 7560 11 a b c d pre11 dest = true := by
    rintro a b c d ⟨ha,hb,hc,hd,⟨hat,h9⟩,hs⟩
    apply localBack
    intro hl
    by_cases ht : (a,b,c,d) ∈ tested
    · exact noChildren a b c d ht
    by_cases he : (a,b,c,d) ∈ extra
    · exact noExtra a b c d he
    exact e a b c d ha hb hc hd hat h9 hs hl ht he
  have ht := advance_sparse (M := 7560) (t := 11) dest (by decide) (by decide)
    (verified 83160 _ valid83160) hp hs
  intro i j k l hc
  simpa only [dest,List.contains_eq_mem,decide_eq_true_eq] using ht i j k l hc

end A000166.Quad.R15
