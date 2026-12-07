import Tally18
import Table11
open Sumner.Round55 Sumner.Round56
namespace Sumner.Round57
open private ev checked from Table11
set_option maxRecDepth 100000
set_option maxHeartbeats 0
private theorem pass11 : allPass ev=true := by decide +kernel
def count11 := countBoundary ev
theorem tally11 : count11=0 := by decide +kernel
theorem band11 (v : Nat) (hit : b11.rows.find v=some v) : exactRow b11.arcs v := by
  intro V _ _ G _ sz t lo ex mix
  exact covered ev checked pass11 hit G sz t lo ex mix
end Sumner.Round57
