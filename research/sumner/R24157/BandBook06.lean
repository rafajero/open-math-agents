import Tally18
import Table06
open Sumner.Round55 Sumner.Round56
namespace Sumner.Round57
open private ev checked from Table06
set_option maxRecDepth 100000
set_option maxHeartbeats 0
private theorem pass6 : allPass ev=true := by decide +kernel
def count6 := countBoundary ev
theorem tally6 : count6=8 := by decide +kernel
theorem band6 (v : Nat) (hit : b6.rows.find v=some v) : exactRow b6.arcs v := by
  intro V _ _ G _ sz t lo ex mix
  exact covered ev checked pass6 hit G sz t lo ex mix
end Sumner.Round57
