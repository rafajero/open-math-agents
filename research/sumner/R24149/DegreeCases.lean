import DegreeBridge
open Finset Sumner.Round48 Sumner.Repeated
namespace Sumner.Round49
theorem pat0_0_0 : Pattern mix0_0 (2,false) (3,false) := by unfold Pattern; decide +kernel
theorem pat0_0_1 : Pattern mix0_0 (3,false) (2,false) := by unfold Pattern; decide +kernel
theorem pat0_1_0 : Pattern mix0_1 (2,true) (3,true) := by unfold Pattern; decide +kernel
theorem pat0_1_1 : Pattern mix0_1 (3,true) (2,true) := by unfold Pattern; decide +kernel
theorem pat1_0_0 : Pattern mix1_0 (1,true) (2,true) := by unfold Pattern; decide +kernel
theorem pat1_0_1 : Pattern mix1_0 (2,true) (1,true) := by unfold Pattern; decide +kernel
theorem pat1_1_0 : Pattern mix1_1 (1,false) (2,false) := by unfold Pattern; decide +kernel
theorem pat1_1_1 : Pattern mix1_1 (2,false) (1,false) := by unfold Pattern; decide +kernel
theorem pat2_0_0 : Pattern mix2_0 (1,true) (3,false) := by unfold Pattern; decide +kernel
theorem pat2_0_1 : Pattern mix2_0 (3,false) (1,true) := by unfold Pattern; decide +kernel
theorem pat2_1_0 : Pattern mix2_1 (1,false) (3,true) := by unfold Pattern; decide +kernel
theorem pat2_1_1 : Pattern mix2_1 (3,true) (1,false) := by unfold Pattern; decide +kernel
end Sumner.Round49
