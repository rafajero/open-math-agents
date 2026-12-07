import Sections
namespace Sumner.Round55
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
def b31 : Book := ⟨[(0,1),(1,4),(1,5),(2,0),(3,0)],[⟨[0,1,2,3,4,5],false⟩,⟨[0,1,2,3,5,4],false⟩,⟨[0,1,3,2,4,5],false⟩,⟨[0,1,3,2,5,4],false⟩,⟨[1,0,4,5,2,3],true⟩,⟨[1,0,4,5,3,2],true⟩,⟨[1,0,5,4,2,3],true⟩,⟨[1,0,5,4,3,2],true⟩],(.node 280202 (.node 83594 (.node 18315 (.node 18075 (.node 18059 (.node 18058 .nil .nil) .nil) (.node 18314 .nil .nil)) (.node 22411 (.node 22410 (.node 18331 .nil .nil) .nil) (.node 22427 .nil .nil))) (.node 83867 (.node 83850 (.node 83611 (.node 83595 .nil .nil) .nil) (.node 83851 .nil .nil)) (.node 87947 (.node 87946 .nil .nil) (.node 87963 .nil .nil)))) (.node 284554 (.node 280475 (.node 280458 (.node 280219 (.node 280203 .nil .nil) .nil) (.node 280459 .nil .nil)) (.node 284299 (.node 284298 .nil .nil) (.node 284315 .nil .nil))) (.node 292746 (.node 288906 (.node 284571 (.node 284555 .nil .nil) .nil) (.node 288907 .nil .nil)) (.node 293002 (.node 292747 .nil .nil) (.node 350090 .nil .nil)))))⟩
private theorem head0 : headOK b31 6 0=true := by decide +kernel
private theorem head1 : headOK b31 6 1=true := by decide +kernel
private theorem head2 : headOK b31 6 2=true := by decide +kernel
private theorem head3 : headOK b31 6 3=true := by decide +kernel
private theorem head4 : headOK b31 6 4=true := by decide +kernel
private theorem head5 : headOK b31 6 5=true := by decide +kernel
private theorem head6 : headOK b31 6 6=true := by decide +kernel
private theorem head7 : headOK b31 6 7=true := by decide +kernel
private theorem head8 : headOK b31 6 8=true := by decide +kernel
private theorem head9 : headOK b31 6 9=true := by decide +kernel
private theorem head10 : headOK b31 6 10=true := by decide +kernel
private theorem head11 : headOK b31 6 11=true := by decide +kernel
theorem ok31 : b31.covers 6=true := by
  apply ofHeads (by decide +kernel)
  intro j
  fin_cases j
  · exact head0
  · exact head1
  · exact head2
  · exact head3
  · exact head4
  · exact head5
  · exact head6
  · exact head7
  · exact head8
  · exact head9
  · exact head10
  · exact head11
end Sumner.Round55
