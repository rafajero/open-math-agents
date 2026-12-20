import Finish
import A000166FourPrimeResidues
namespace A000166.Quad
open A000166.FourPrimeResidues
theorem toTerminal (i j k l : ℕ)
    (hp : (i%166320,j%166320,k%166320,l%166320) ∈ targets) :
    terminalClasses i j k l := by
  simp only [targets, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hp
  unfold terminalClasses
  tauto
theorem front_excludes (i j k l : ℕ)
    (hp : (i%83160,j%83160,k%83160,l%83160) ∈ front) : ¬ Candidate i j k l := by
  intro hc
  have ht := toTerminal i j k l (endFour i j k l hc hp)
  obtain ⟨a,_,_,he⟩ := hc
  apply no_square_in_terminal_classes i j k l a ht
  have hpw (b e : ℕ) : (b ^ e) ^ 2 = (b ^ 2) ^ e := by
    rw [← pow_mul, Nat.mul_comm e 2, pow_mul]
  simp only [mul_pow,hpw]
  exact he
theorem no_square_front (i j k l a : ℕ) (hl : 0 < l)
    (hp : (i%83160,j%83160,k%83160,l%83160) ∈ front) :
    numDerangements (3 * (5 ^ i * 7 ^ j * 13 ^ k * 17 ^ l) ^ 2 + 1) ≠ a ^ 2 :=
  fun hs => front_excludes i j k l hp (candidate_of_square i j k l a hl hs)
end A000166.Quad
