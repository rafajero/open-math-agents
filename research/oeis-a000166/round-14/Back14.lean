import Pos0
import Pos12
import Pos24
import Pos36
import Pos48
import Pos60
import Pos72
import Pos84
import Pos96
import Pos108
import Pos120
import Pos132
import Pos144
import Pos156
namespace A000166.Quad.R14
open R13
theorem positive : listed.all accepted = true := by
  simp only [listed,List.all_append,verified0,verified12,verified24,verified36,verified48,verified60,verified72,verified84,verified96,verified108,verified120,verified132,verified144,verified156,Bool.and_true]

def empty11 (a b c d : ℕ) : Prop :=
  mask 7560 11 a b c d pre11 (2^14641-1) = 0

theorem localBack (a b c d : ℕ)
    (h : (a,b,c,d) ∉ listed → empty11 a b c d) :
    checkChildren 7560 11 a b c d pre11 dest = true := by
  by_cases hl : (a,b,c,d) ∈ listed
  · have hb := List.all_eq_true.mp positive (a,b,c,d) hl
    unfold accepted at hb
    exact hb
  · have e := h hl
    unfold empty11 at e
    unfold checkChildren
    rw [show (11:ℕ)^4 = 14641 by decide,e,Nat.zero_mod]
    rfl
end A000166.Quad.R14
