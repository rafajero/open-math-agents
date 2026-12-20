import Join17
namespace A000166.Quad.R17
open QuadLift R13 R14 R15 R16

def sixRules := data2520.map RuleData.out ++ data7560.map RuleData.out

theorem validSix : valid 7560 sixRules := by
  intro r hr
  rcases List.mem_append.mp hr with h|h
  · obtain ⟨hd,hs⟩ := verified 2520 data2520 valid2520 r h
    have he := dvd_trans hd (by decide : 2520 ∣ 7560)
    refine ⟨he,?_⟩
    intro i j k l hc
    have e := hs i j k l hc
    unfold Filter.test at *
    rw [reduceDot 7560 _ _ _ _ _ _ _ _ _ he,← reduceDot 2520 _ _ _ _ _ _ _ _ _ hd]
    exact e
  · exact verified 7560 data7560 valid7560 r h

def path6 : List Step := [(6,sixRules),(11,data83160.map RuleData.out)]
theorem good6 : Good 1260 path6 83160 :=
  Good.step (by decide) (by decide) validSix
    (Good.step (by decide) (by decide) (verified 83160 _ valid83160) (Good.done _))

theorem skip6 (i j k l : ℕ) (hc : Candidate i j k l)
    (h : here 1260 i j k l (run dest 1260 path6)) : False := by
  apply front_excludes i j k l _ hc
  simpa only [here,dest,List.contains_eq_mem,decide_eq_true_eq] using onePath good6 hc h

end A000166.Quad.R17
