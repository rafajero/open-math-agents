import Tally18
import Table00
open Sumner.Round55 Sumner.Round56
namespace Sumner.Round57
open private ev checked from Table00
set_option maxRecDepth 100000
set_option maxHeartbeats 0
private theorem pass0 : allPass ev=true := by decide +kernel
def count0 := countBoundary ev
theorem tally0 : count0=0 := by decide +kernel
theorem band0 (v : Nat) (hit : b0.rows.find v=some v) : exactRow b0.arcs v := by
  intro V _ _ G _ sz t lo ex mix
  exact covered ev checked pass0 hit G sz t lo ex mix
end Sumner.Round57
