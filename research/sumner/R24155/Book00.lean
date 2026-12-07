import Orbit
namespace Sumner.Round55
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
def b0 : Book := ⟨[(0,1),(0,2),(0,3),(0,4)],[⟨[0,1,2,3,4],false⟩,⟨[0,1,2,4,3],false⟩,⟨[0,1,3,2,4],false⟩,⟨[0,1,3,4,2],false⟩,⟨[0,1,4,2,3],false⟩,⟨[0,1,4,3,2],false⟩,⟨[0,2,1,3,4],false⟩,⟨[0,2,1,4,3],false⟩,⟨[0,2,3,1,4],false⟩,⟨[0,2,3,4,1],false⟩,⟨[0,2,4,1,3],false⟩,⟨[0,2,4,3,1],false⟩,⟨[0,3,1,2,4],false⟩,⟨[0,3,1,4,2],false⟩,⟨[0,3,2,1,4],false⟩,⟨[0,3,2,4,1],false⟩,⟨[0,3,4,1,2],false⟩,⟨[0,3,4,2,1],false⟩,⟨[0,4,1,2,3],false⟩,⟨[0,4,1,3,2],false⟩,⟨[0,4,2,1,3],false⟩,⟨[0,4,2,3,1],false⟩,⟨[0,4,3,1,2],false⟩,⟨[0,4,3,2,1],false⟩],(.node 140393 (.node 74856 (.node 9337 (.node 9321 (.node 9320 .nil .nil) .nil) (.node 13689 (.node 9593 .nil .nil) .nil)) (.node 75129 (.node 74873 (.node 74857 .nil .nil) .nil) (.node 140392 (.node 79225 .nil .nil) .nil))) (.node 144761 (.node 144488 (.node 140665 (.node 140409 .nil .nil) .nil) (.node 144505 (.node 144489 .nil .nil) .nil)) (.node 152953 (.node 149369 (.node 149145 .nil .nil) .nil) (.node 210297 .nil .nil))))⟩
theorem ok0 : b0.covers 5=true := by decide +kernel
end Sumner.Round55
