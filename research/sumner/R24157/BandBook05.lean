import Tally18
import Table05
open Sumner.Round55 Sumner.Round56
namespace Sumner.Round57
open private ev checked from Table05
set_option maxRecDepth 100000
set_option maxHeartbeats 0
private theorem pass5 : allPass ev=true := by decide +kernel
def count5 := countBoundary ev
theorem tally5 : count5=8 := by decide +kernel
theorem band5 (v : Nat) (hit : b5.rows.find v=some v) : exactRow b5.arcs v := by
  intro V _ _ G _ sz t lo ex mix
  exact covered ev checked pass5 hit G sz t lo ex mix
end Sumner.Round57
