import Orbit
namespace Sumner.Round55
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
def b2 : Book := ⟨[(0,1),(0,2),(3,0),(4,0)],[⟨[0,1,2,3,4],false⟩,⟨[0,1,2,4,3],false⟩,⟨[0,2,1,3,4],false⟩,⟨[0,2,1,4,3],false⟩,⟨[0,3,4,1,2],true⟩,⟨[0,3,4,2,1],true⟩,⟨[0,4,3,1,2],true⟩,⟨[0,4,3,2,1],true⟩],(.node 140649 (.node 13672 (.node 9576 (.node 9321 (.node 9320 .nil .nil) (.node 9337 .nil .nil)) (.node 9593 (.node 9577 .nil .nil) .nil)) (.node 140393 (.node 13689 (.node 13673 .nil .nil) (.node 140392 .nil .nil)) (.node 140648 (.node 140409 .nil .nil) .nil))) (.node 144761 (.node 144505 (.node 144488 (.node 140665 .nil .nil) (.node 144489 .nil .nil)) (.node 144745 (.node 144744 .nil .nil) .nil)) (.node 152937 (.node 149097 (.node 149096 .nil .nil) (.node 152936 .nil .nil)) (.node 210280 (.node 153192 .nil .nil) .nil))))⟩
theorem ok2 : b2.covers 5=true := by decide +kernel
end Sumner.Round55
