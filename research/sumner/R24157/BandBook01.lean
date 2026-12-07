import Tally18
import Table01
open Sumner.Round55 Sumner.Round56
namespace Sumner.Round57
open private ev checked from Table01
set_option maxRecDepth 100000
set_option maxHeartbeats 0
private theorem pass1 : allPass ev=true := by decide +kernel
def count1 := countBoundary ev
theorem tally1 : count1=0 := by decide +kernel
theorem band1 (v : Nat) (hit : b1.rows.find v=some v) : exactRow b1.arcs v := by
  intro V _ _ G _ sz t lo ex mix
  exact covered ev checked pass1 hit G sz t lo ex mix
end Sumner.Round57
