import Tally18
import Table04
open Sumner.Round55 Sumner.Round56
namespace Sumner.Round57
open private ev checked from Table04
set_option maxRecDepth 100000
set_option maxHeartbeats 0
private theorem pass4 : allPass ev=true := by decide +kernel
def count4 := countBoundary ev
theorem tally4 : count4=0 := by decide +kernel
theorem band4 (v : Nat) (hit : b4.rows.find v=some v) : exactRow b4.arcs v := by
  intro V _ _ G _ sz t lo ex mix
  exact covered ev checked pass4 hit G sz t lo ex mix
end Sumner.Round57
