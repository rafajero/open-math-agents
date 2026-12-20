import Crt17
namespace A000166.Quad.R17
open QuadLift R13 R14 R15 R16

abbrev Item := Fin 56 × ℕ
def rf (u : Fin 56) := (data83160.map RuleData.out)[u.val]'(by exact u.isLt)
def matches11 (i j k l : ℕ) (u : Item) := tag11 (rf u.1) i j k l = u.2
def inter : List Item → ℕ → ℕ
  | [], m => m
  | u::us, m => inter us (m &&& part (rf u.1) u.2)

theorem inter_hit (i j k l : ℕ) (hc : Candidate i j k l) (hp : special i j k l)
    (us : List Item) (hu : ∀ u ∈ us, matches11 (i%7560) (j%7560) (k%7560) (l%7560) u)
    (m : ℕ) (hm : m.testBit (pos3 i j k) = true) :
    (inter us m).testBit (pos3 i j k) = true := by
  induction us generalizing m with
  | nil => exact hm
  | cons u us ih =>
    have hr : rf u.1 ∈ data83160.map RuleData.out := List.getElem_mem _
    have hv := verified 83160 _ valid83160 _ hr
    have he := part_hit _ hv i j k l hc hp
    rw [← tag11_mod _ hv.1,show tag11 (rf u.1) (i%7560) (j%7560) (k%7560) (l%7560)
        = u.2 from hu u (by simp)] at he
    rw [inter]
    apply ih (fun v h => hu v (List.mem_cons_of_mem _ h))
    rw [Nat.testBit_and,hm,he]; rfl

abbrev Bundle := List Item × List (List Item)
def checkB (b : Bundle) :=
  let v := inter b.1 (2^1331-1)
  b.2.all (fun t => inter t v == 0)

def applies (i j k l : ℕ) (b : Bundle) :=
  (∀ u ∈ b.1, matches11 i j k l u) ∧ ∃ t ∈ b.2, ∀ u ∈ t, matches11 i j k l u

theorem skipB (i j k l : ℕ) (hc : Candidate i j k l) (hp : special i j k l)
    (b : Bundle) (hb : checkB b = true) :
    ¬ applies (i%7560) (j%7560) (k%7560) (l%7560) b := by
  rintro ⟨hs,t,ht,h⟩
  have h0 : (2^1331-1:ℕ).testBit (pos3 i j k) = true := by
    rw [Nat.testBit_two_pow_sub_one]
    apply decide_eq_true
    unfold pos3 code
    omega
  have e := inter_hit i j k l hc hp t h _ (inter_hit i j k l hc hp b.1 hs _ h0)
  have hz := List.all_eq_true.mp hb t ht
  rw [beq_iff_eq.mp hz] at e
  simp at e
end A000166.Quad.R17
