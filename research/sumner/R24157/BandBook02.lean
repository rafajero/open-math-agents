import Tally18
import Table02
open Sumner.Round55 Sumner.Round56
namespace Sumner.Round57
open private ev checked from Table02
set_option maxRecDepth 100000
set_option maxHeartbeats 0
private theorem pass2 : allPass ev=true := by decide +kernel
def count2 := countBoundary ev
theorem tally2 : count2=0 := by decide +kernel
theorem band2 (v : Nat) (hit : b2.rows.find v=some v) : exactRow b2.arcs v := by
  intro V _ _ G _ sz t lo ex mix
  exact covered ev checked pass2 hit G sz t lo ex mix
end Sumner.Round57
