import Orbit
namespace Sumner.Round55
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
def b28 : Book := ⟨[(0,1),(0,2),(0,3),(4,1),(5,1)],[⟨[0,1,2,3,4,5],false⟩,⟨[0,1,2,3,5,4],false⟩,⟨[0,1,3,2,4,5],false⟩,⟨[0,1,3,2,5,4],false⟩,⟨[1,0,4,5,2,3],true⟩,⟨[1,0,4,5,3,2],true⟩,⟨[1,0,5,4,2,3],true⟩,⟨[1,0,5,4,3,2],true⟩],(.node 280202 (.node 83594 (.node 18315 (.node 18075 (.node 18059 (.node 18058 .nil .nil) .nil) (.node 18314 .nil .nil)) (.node 22411 (.node 22410 (.node 18331 .nil .nil) .nil) (.node 22427 .nil .nil))) (.node 83867 (.node 83850 (.node 83611 (.node 83595 .nil .nil) .nil) (.node 83851 .nil .nil)) (.node 87947 (.node 87946 .nil .nil) (.node 87963 .nil .nil)))) (.node 284554 (.node 280475 (.node 280458 (.node 280219 (.node 280203 .nil .nil) .nil) (.node 280459 .nil .nil)) (.node 284299 (.node 284298 .nil .nil) (.node 284315 .nil .nil))) (.node 292746 (.node 288906 (.node 284571 (.node 284555 .nil .nil) .nil) (.node 288907 .nil .nil)) (.node 293002 (.node 292747 .nil .nil) (.node 350090 .nil .nil)))))⟩
theorem ok28 : b28.covers 6=true := by decide +kernel
end Sumner.Round55
