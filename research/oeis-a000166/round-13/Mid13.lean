import Sig13
import Block130
import Block131
import Block132
import Block133
import Block134
import Block135
import Block136
import Block137
namespace A000166.Quad.R13
def rules1260 : List Filter := [f1260q29, f1260q43, f1260q71, f1260q113, f1260q127, f1260q211, f1260q281, f1260q337, f1260q379, f1260q421, f1260q631, f1260q673, f1260q757, f1260q883, f1260q1009, f1260q1051, f1260q2017, f1260q2521, f1260q3361, f1260q3529, f1260q4201, f1260q5881, f1260q6301, f1260q7561, f1260q8821, f1260q12601, f1260q15121, f1260q20161, f1260q30241, f1260q35281]
theorem ok1260 : valid 1260 rules1260 := by
  intro r hr
  simp only [rules1260, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨by decide,sound1260q29⟩
  · exact ⟨by decide,sound1260q43⟩
  · exact ⟨by decide,sound1260q71⟩
  · exact ⟨by decide,sound1260q113⟩
  · exact ⟨by decide,sound1260q127⟩
  · exact ⟨by decide,sound1260q211⟩
  · exact ⟨by decide,sound1260q281⟩
  · exact ⟨by decide,sound1260q337⟩
  · exact ⟨by decide,sound1260q379⟩
  · exact ⟨by decide,sound1260q421⟩
  · exact ⟨by decide,sound1260q631⟩
  · exact ⟨by decide,sound1260q673⟩
  · exact ⟨by decide,sound1260q757⟩
  · exact ⟨by decide,sound1260q883⟩
  · exact ⟨by decide,sound1260q1009⟩
  · exact ⟨by decide,sound1260q1051⟩
  · exact ⟨by decide,sound1260q2017⟩
  · exact ⟨by decide,sound1260q2521⟩
  · exact ⟨by decide,sound1260q3361⟩
  · exact ⟨by decide,sound1260q3529⟩
  · exact ⟨by decide,sound1260q4201⟩
  · exact ⟨by decide,sound1260q5881⟩
  · exact ⟨by decide,sound1260q6301⟩
  · exact ⟨by decide,sound1260q7561⟩
  · exact ⟨by decide,sound1260q8821⟩
  · exact ⟨by decide,sound1260q12601⟩
  · exact ⟨by decide,sound1260q15121⟩
  · exact ⟨by decide,sound1260q20161⟩
  · exact ⟨by decide,sound1260q30241⟩
  · exact ⟨by decide,sound1260q35281⟩
def at1260 := region 180 7 rules1260 at180

theorem reach1260 : covers 1260 at1260 :=
  enlarge (M := 180) (t := 7) (by decide) (by decide) ok1260 reach180

def TailOK (path : List Step) :=
  ∀ a b c d : ℕ, a < 1260 → b < 1260 → c < 1260 → d < 1260 →
    at1260 a b c d → run dest 1260 path a b c d = true

theorem finish1260 {path : List Step} (g : Good 1260 path 83160)
    (h : TailOK path) : FrontCover := by
  have h' : covers 1260 (fun a b c d => run dest 1260 path a b c d = true) :=
    fun i j k l hc => h _ _ _ _ (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide))
      (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide)) (reach1260 i j k l hc)
  intro i j k l hc
  simpa only [dest,List.contains_eq_mem,decide_eq_true_eq] using propagate dest g h' i j k l hc
end A000166.Quad.R13
