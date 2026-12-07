import Orbit
namespace Sumner.Round55
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
def b17 : Book := ⟨[(0,1),(0,2),(0,3),(4,0),(5,0)],[⟨[0,1,2,3,4,5],false⟩,⟨[0,1,2,3,5,4],false⟩,⟨[0,1,3,2,4,5],false⟩,⟨[0,1,3,2,5,4],false⟩,⟨[0,2,1,3,4,5],false⟩,⟨[0,2,1,3,5,4],false⟩,⟨[0,2,3,1,4,5],false⟩,⟨[0,2,3,1,5,4],false⟩,⟨[0,3,1,2,4,5],false⟩,⟨[0,3,1,2,5,4],false⟩,⟨[0,3,2,1,4,5],false⟩,⟨[0,3,2,1,5,4],false⟩],(.node 153482 (.node 149386 (.node 149131 (.node 149130 .nil .nil) (.node 149147 .nil .nil)) (.node 149403 (.node 149387 .nil .nil) .nil)) (.node 219018 (.node 153499 (.node 153483 .nil .nil) .nil) (.node 219035 (.node 219019 .nil .nil) .nil)))⟩
theorem ok17 : b17.covers 6=true := by decide +kernel
end Sumner.Round55
