import Set17x0
import Set17x1
import Set17x2
import Set17x3
namespace A000166.Quad.R17
open R13 R14 R15 R16

def records17 := psSet17x0 ++ psSet17x1 ++ psSet17x2 ++ psSet17x3
def codes17 := records17.map (fun x => x/320)
theorem records17_ok : records17.all (stamp (paths bBundle17)) = true := by
  simp only [records17,List.all_append,okSet17x0,okSet17x1,okSet17x2,okSet17x3]
  rfl
def admissibleCode (v : ℕ) :=
  decide (v < 7560^4) && (19*(v/7560/7560/7560) + 7*(v/7560/7560%7560) +
    46*(v/7560%7560) + 49*(v%7560))%5 == 2

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem census17 : codes17.length = 3194 ∧ codes17.IsChain (· < ·) ∧
    codes17.all admissibleCode = true := by decide +kernel

theorem distinct17 : codes17.Nodup :=
  census17.2.1.pairwise.nodup

theorem noCode (i j k l : ℕ) (hc : Candidate i j k l) :
    encodeP (i%7560) (j%7560) (k%7560) (l%7560) ∉ codes17 := by
  intro h
  have hs := List.all_eq_true.mp census17.2.2 _ h
  have ed (a b : ℕ) : (a*7560 + b%7560)/7560 = a := by omega
  have hp : special i j k l := by
    simp only [admissibleCode,Bool.and_eq_true,beq_iff_eq] at hs
    have e := hs.2
    simp only [encodeP,ed,Nat.add_mod,Nat.mul_mod_left,Nat.zero_add,Nat.mod_mod] at e
    unfold special
    have he := reduceDot 7560 5 19 7 46 49 i j k l (by decide)
    rw [← he]
    simpa only [Nat.add_mod,Nat.mul_mod_left,Nat.zero_add,Nat.mod_mod] using e
  obtain ⟨x,hx,ex⟩ := List.mem_map.mp h
  exact skipStamp i j k l hc hp x (List.all_eq_true.mp records17_ok x hx) ex
end A000166.Quad.R17
