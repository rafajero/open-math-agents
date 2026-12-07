import Tally18
import Table13
open Sumner.Round55 Sumner.Round56
namespace Sumner.Round57
open private ev checked from Table13
set_option maxRecDepth 100000
set_option maxHeartbeats 0
private theorem pass13 : allPass ev=true := by decide +kernel
def count13 := countBoundary ev
theorem tally13 : count13=24 := by decide +kernel
theorem band13 (v : Nat) (hit : b13.rows.find v=some v) : exactRow b13.arcs v := by
  intro V _ _ G _ sz t lo ex mix
  exact covered ev checked pass13 hit G sz t lo ex mix
end Sumner.Round57
