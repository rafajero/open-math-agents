import Stamp
namespace A000166.Quad.R17
open QuadLift R13 R14 R15 R16

def sub (a b c d : ℕ) (u : Item) : Prop :=
  let v := part (rf u.1) (tag11 (rf u.1) a b c d)
  v &&& part (rf u.1) u.2 = v

theorem matches_sub (a b c d : ℕ) (u : Item) (h : matches11 a b c d u) : sub a b c d u := by
  unfold matches11 at h
  simp only [sub,h,Nat.and_self]

theorem sub_hit (i j k l : ℕ) (hc : Candidate i j k l) (hp : special i j k l)
    (us : List Item) (hu : ∀ u ∈ us, sub (i%7560) (j%7560) (k%7560) (l%7560) u)
    (m : ℕ) (hm : m.testBit (pos3 i j k) = true) :
    (inter us m).testBit (pos3 i j k) = true := by
  induction us generalizing m with
  | nil => exact hm
  | cons u us ih =>
    have hr : rf u.1 ∈ data83160.map RuleData.out := List.getElem_mem _
    have hv := verified 83160 _ valid83160 _ hr
    have he := part_hit _ hv i j k l hc hp
    rw [← tag11_mod _ hv.1] at he
    have hx := congrArg (fun m : ℕ => m.testBit (pos3 i j k)) (hu u (by simp))
    simp only [Nat.testBit_and,he,Bool.true_and] at hx
    rw [inter]
    apply ih (fun v h => hu v (List.mem_cons_of_mem _ h))
    rw [Nat.testBit_and,hm,hx]; rfl

theorem skipSub (i j k l : ℕ) (hc : Candidate i j k l) (hp : special i j k l)
    (t : List Item) (ht : t ∈ paths bBundle17)
    (h : ∀ u ∈ t, sub (i%7560) (j%7560) (k%7560) (l%7560) u) : False := by
  obtain ⟨b,hb,ht⟩ := List.mem_flatMap.mp ht
  obtain ⟨s,hs,rfl⟩ := List.mem_map.mp ht
  have h0 : (2^1331-1:ℕ).testBit (pos3 i j k) = true := by
    rw [Nat.testBit_two_pow_sub_one]
    apply decide_eq_true
    unfold pos3 code
    omega
  have e := sub_hit i j k l hc hp s (fun u hu => h u (List.mem_append_right _ hu)) _
    (sub_hit i j k l hc hp b.1 (fun u hu => h u (List.mem_append_left _ hu)) _ h0)
  have hz := List.all_eq_true.mp (List.all_eq_true.mp goodBundle17 b hb) s hs
  rw [beq_iff_eq.mp hz] at e
  simp at e
end A000166.Quad.R17
