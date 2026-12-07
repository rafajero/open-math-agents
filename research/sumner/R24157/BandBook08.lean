import Tally18
import Table08
open Sumner.Round55 Sumner.Round56
namespace Sumner.Round57
open private ev checked from Table08
set_option maxRecDepth 100000
set_option maxHeartbeats 0
private theorem pass8 : allPass ev=true := by decide +kernel
def count8 := countBoundary ev
theorem tally8 : count8=18 := by decide +kernel
theorem band8 (v : Nat) (hit : b8.rows.find v=some v) : exactRow b8.arcs v := by
  intro V _ _ G _ sz t lo ex mix
  exact covered ev checked pass8 hit G sz t lo ex mix
end Sumner.Round57
