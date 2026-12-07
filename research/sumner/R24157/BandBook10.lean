import Tally18
import Table10
open Sumner.Round55 Sumner.Round56
namespace Sumner.Round57
open private ev checked from Table10
set_option maxRecDepth 100000
set_option maxHeartbeats 0
private theorem pass10 : allPass ev=true := by decide +kernel
def count10 := countBoundary ev
theorem tally10 : count10=0 := by decide +kernel
theorem band10 (v : Nat) (hit : b10.rows.find v=some v) : exactRow b10.arcs v := by
  intro V _ _ G _ sz t lo ex mix
  exact covered ev checked pass10 hit G sz t lo ex mix
end Sumner.Round57
