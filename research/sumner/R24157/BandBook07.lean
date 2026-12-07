import Tally18
import Table07
open Sumner.Round55 Sumner.Round56
namespace Sumner.Round57
open private ev checked from Table07
set_option maxRecDepth 100000
set_option maxHeartbeats 0
private theorem pass7 : allPass ev=true := by decide +kernel
def count7 := countBoundary ev
theorem tally7 : count7=18 := by decide +kernel
theorem band7 (v : Nat) (hit : b7.rows.find v=some v) : exactRow b7.arcs v := by
  intro V _ _ G _ sz t lo ex mix
  exact covered ev checked pass7 hit G sz t lo ex mix
end Sumner.Round57
