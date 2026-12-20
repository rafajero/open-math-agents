import Blocks
namespace A000166.Quad.R15
open R14

def kept (xs : List Point4) := xs.filter (atPoint pass9)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem census : front.length = 163 ∧ (kept front).length = 75 ∧
    listed.length = 163 ∧ (kept listed).length = 75 ∧
    tested.length = 108 ∧ (kept tested).length = 57 := by decide +kernel

theorem narrow (i j k l : ℕ) (hc : Candidate i j k l) (xs : List Point4)
    (M : ℕ) (hM : 180 ∣ M) :
    (i%M,j%M,k%M,l%M) ∈ kept xs ↔ (i%M,j%M,k%M,l%M) ∈ xs := by
  have h := (passMod M i j k l hM).trans (nineValid i j k l hc)
  simp only [kept,List.mem_filter,atPoint,h,and_true]

theorem narrowFront : FrontCover ↔ covers 83160
    (fun a b c d => (a,b,c,d) ∈ kept front) := by
  constructor
  · intro hf i j k l hc
    exact (narrow i j k l hc front 83160 (by decide)).mpr (hf i j k l hc)
  · intro hf i j k l hc
    exact (narrow i j k l hc front 83160 (by decide)).mp (hf i j k l hc)

end A000166.Quad.R15
