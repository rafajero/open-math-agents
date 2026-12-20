import Narrow
import Q20161
import Q12097
import Q19009
import Q47521
import Q26881
import Q8641
import Q21121
import Q28513
import Q43201
namespace A000166.Quad
theorem lastGood : ∀ r ∈ lastRules, Sound 166320 r := by
  intro r h
  simp only [lastRules,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact validQ97
  · exact validQ193
  · exact validQ353
  · exact validQ673
  · exact validQ577
  · exact validQ449
  · exact validQ2017
  · exact validQ3169
  · exact validQ3361
  · exact validQ2113
  · exact validQ5281
  · exact validQ1153
  · exact validQ2593
  · exact validQ7393
  · exact validQ6337
  · exact validQ3457
  · exact validQ20161
  · exact validQ641
  · exact validQ12097
  · exact validQ1409
  · exact validQ19009
  · exact validQ47521
  · exact validQ26881
  · exact validQ8641
  · exact validQ21121
  · exact validQ28513
  · exact validQ43201
theorem endFour (i j k l : ℕ) (hc : Candidate i j k l)
    (hp : (i%83160,j%83160,k%83160,l%83160) ∈ front) :
    (i%166320,j%166320,k%166320,l%166320) ∈ targets :=
  lastFour i j k l hp (fun r hr => lastGood r hr i j k l hc)
end A000166.Quad
