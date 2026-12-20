import Power31
import Power37
namespace A000166.Quad.R18
open R13 R14 R15 R16 R17

theorem coord31 (i j k l : ℕ) (hc : Candidate i j k l) (h : case961 i j k l) :
    l%31 = (28+4*i+15*j+9*k)%31 := by
  have e := project961 i j k l hc h
  omega

theorem coord37 (i j k l : ℕ) (hc : Candidate i j k l) (h : case1369 i j k l) :
    l%37 = (4+2*i+31*j+22*k)%37 := by
  have e := project1369 i j k l hc h
  omega

theorem both_mod (i j k l : ℕ) (hc : Candidate i j k l) (ha : case961 i j k l)
    (hb : case1369 i j k l) :
    l%1147 = (152+779*i+697*j+133*k)%1147 := by
  have h := coord31 _ _ _ _ hc ha
  have t := coord37 _ _ _ _ hc hb
  omega

def violates (i j k l : ℕ) :=
  (case961 i j k l ∧ l%31 ≠ (28+4*i+15*j+9*k)%31) ∨
  (case1369 i j k l ∧ l%37 ≠ (4+2*i+31*j+22*k)%37)

theorem arithmetic_cut (i j k l : ℕ) (hc : Candidate i j k l) :
    ¬ violates i j k l := by
  rintro (⟨h,e⟩|⟨h,e⟩)
  · exact e (coord31 i j k l hc h)
  · exact e (coord37 i j k l hc h)
end A000166.Quad.R18
