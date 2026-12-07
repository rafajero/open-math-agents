import Orbit
namespace Sumner.Round55
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
def b16 : Book := ⟨[(0,1),(0,2),(0,3),(0,4),(5,0)],[⟨[0,1,2,3,4,5],false⟩,⟨[0,1,2,4,3,5],false⟩,⟨[0,1,3,2,4,5],false⟩,⟨[0,1,3,4,2,5],false⟩,⟨[0,1,4,2,3,5],false⟩,⟨[0,1,4,3,2,5],false⟩,⟨[0,2,1,3,4,5],false⟩,⟨[0,2,1,4,3,5],false⟩,⟨[0,2,3,1,4,5],false⟩,⟨[0,2,3,4,1,5],false⟩,⟨[0,2,4,1,3,5],false⟩,⟨[0,2,4,3,1,5],false⟩,⟨[0,3,1,2,4,5],false⟩,⟨[0,3,1,4,2,5],false⟩,⟨[0,3,2,1,4,5],false⟩,⟨[0,3,2,4,1,5],false⟩,⟨[0,3,4,1,2,5],false⟩,⟨[0,3,4,2,1,5],false⟩,⟨[0,4,1,2,3,5],false⟩,⟨[0,4,1,3,2,5],false⟩,⟨[0,4,2,1,3,5],false⟩,⟨[0,4,2,3,1,5],false⟩,⟨[0,4,3,1,2,5],false⟩,⟨[0,4,3,2,1,5],false⟩],(.node 149403 (.node 149146 (.node 149131 (.node 149130 .nil .nil) .nil) (.node 149402 (.node 149147 .nil .nil) .nil)) (.node 219034 (.node 153499 (.node 153498 .nil .nil) .nil) (.node 219035 .nil .nil)))⟩
theorem ok16 : b16.covers 6=true := by decide +kernel
end Sumner.Round55
