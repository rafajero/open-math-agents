import Tally18
import Table14
open Sumner.Round55 Sumner.Round56
namespace Sumner.Round57
open private ev checked from Table14
set_option maxRecDepth 100000
set_option maxHeartbeats 0
private theorem pass14 : allPass ev=true := by decide +kernel
def count14 := countBoundary ev
theorem tally14 : count14=20 := by decide +kernel
theorem band14 (v : Nat) (hit : b14.rows.find v=some v) : exactRow b14.arcs v := by
  intro V _ _ G _ sz t lo ex mix
  exact covered ev checked pass14 hit G sz t lo ex mix
end Sumner.Round57
