import Orbit
namespace Sumner.Round55
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
def b1 : Book := ⟨[(0,1),(0,2),(0,3),(4,0)],[⟨[0,1,2,3,4],false⟩,⟨[0,1,3,2,4],false⟩,⟨[0,2,1,3,4],false⟩,⟨[0,2,3,1,4],false⟩,⟨[0,3,1,2,4],false⟩,⟨[0,3,2,1,4],false⟩],(.node 144489 (.node 74873 (.node 9593 (.node 9336 (.node 9321 (.node 9320 .nil .nil) .nil) (.node 9592 (.node 9337 .nil .nil) .nil)) (.node 74856 (.node 13689 (.node 13688 .nil .nil) .nil) (.node 74872 (.node 74857 .nil .nil) .nil))) (.node 140393 (.node 79224 (.node 75129 (.node 75128 .nil .nil) .nil) (.node 140392 (.node 79225 .nil .nil) .nil)) (.node 140664 (.node 140409 (.node 140408 .nil .nil) .nil) (.node 144488 (.node 140665 .nil .nil) .nil)))) (.node 149401 (.node 149129 (.node 144760 (.node 144505 (.node 144504 .nil .nil) .nil) (.node 149128 (.node 144761 .nil .nil) .nil)) (.node 149369 (.node 149368 (.node 149145 .nil .nil) .nil) (.node 149385 (.node 149384 .nil .nil) .nil))) (.node 210296 (.node 153480 (.node 152953 (.node 152952 .nil .nil) .nil) (.node 153497 (.node 153481 .nil .nil) .nil)) (.node 219017 (.node 219016 (.node 210297 .nil .nil) .nil) (.node 219033 .nil .nil)))))⟩
theorem ok1 : b1.covers 5=true := by decide +kernel
end Sumner.Round55
