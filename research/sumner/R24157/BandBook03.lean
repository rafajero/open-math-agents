import Tally18
import Table03
open Sumner.Round55 Sumner.Round56
namespace Sumner.Round57
open private ev checked from Table03
set_option maxRecDepth 100000
set_option maxHeartbeats 0
private theorem pass3 : allPass ev=true := by decide +kernel
def count3 := countBoundary ev
theorem tally3 : count3=0 := by decide +kernel
theorem band3 (v : Nat) (hit : b3.rows.find v=some v) : exactRow b3.arcs v := by
  intro V _ _ G _ sz t lo ex mix
  exact covered ev checked pass3 hit G sz t lo ex mix
end Sumner.Round57
