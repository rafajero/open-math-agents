/- Burr REC13. Rafael Jerônimo de Lima e Silva and Codex.
   Arithmetic for Hall cuts. Existence of the partitions and matchings
   and the Brooks argument are in Burr_REC13_Duas.md. -/
namespace BurrREC13
theorem fourTips (s : Nat) (a : 1 ≤ s) (b : s ≤ 4) :
    2 * s * (s-1) < s * (s+3) := by
  have c : s = 1 ∨ s = 2 ∨ s = 3 ∨ s = 4 := by omega
  rcases c with rfl|rfl|rfl|rfl <;> decide

theorem regularCut (m s q : Nat) (a : 4 ≤ m) (b : m ≤ 5)
    (small : q + 1 + m ≤ s + 4)
    (src : s+1 ≤ 2*q) (dst : 2*(s+1)+m ≤ 2*m+q+1) : False := by
  omega

theorem combine (m low high : Nat) (l : low ≤ 2*m) (h : high ≤ 7) :
    low + high < 2*(m+5)-2 := by
  omega
end BurrREC13
