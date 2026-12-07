import Sections
namespace Sumner.Round55
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
def b15 : Book := ⟨[(0,1),(0,2),(0,3),(0,4),(0,5)],[⟨[0,1,2,3,4,5],false⟩,⟨[0,1,2,3,5,4],false⟩,⟨[0,1,2,4,3,5],false⟩,⟨[0,1,2,4,5,3],false⟩,⟨[0,1,2,5,3,4],false⟩,⟨[0,1,2,5,4,3],false⟩,⟨[0,1,3,2,4,5],false⟩,⟨[0,1,3,2,5,4],false⟩,⟨[0,1,3,4,2,5],false⟩,⟨[0,1,3,4,5,2],false⟩,⟨[0,1,3,5,2,4],false⟩,⟨[0,1,3,5,4,2],false⟩,⟨[0,1,4,2,3,5],false⟩,⟨[0,1,4,2,5,3],false⟩,⟨[0,1,4,3,2,5],false⟩,⟨[0,1,4,3,5,2],false⟩,⟨[0,1,4,5,2,3],false⟩,⟨[0,1,4,5,3,2],false⟩,⟨[0,1,5,2,3,4],false⟩,⟨[0,1,5,2,4,3],false⟩,⟨[0,1,5,3,2,4],false⟩,⟨[0,1,5,3,4,2],false⟩,⟨[0,1,5,4,2,3],false⟩,⟨[0,1,5,4,3,2],false⟩,⟨[0,2,1,3,4,5],false⟩,⟨[0,2,1,3,5,4],false⟩,⟨[0,2,1,4,3,5],false⟩,⟨[0,2,1,4,5,3],false⟩,⟨[0,2,1,5,3,4],false⟩,⟨[0,2,1,5,4,3],false⟩,⟨[0,2,3,1,4,5],false⟩,⟨[0,2,3,1,5,4],false⟩,⟨[0,2,3,4,1,5],false⟩,⟨[0,2,3,4,5,1],false⟩,⟨[0,2,3,5,1,4],false⟩,⟨[0,2,3,5,4,1],false⟩,⟨[0,2,4,1,3,5],false⟩,⟨[0,2,4,1,5,3],false⟩,⟨[0,2,4,3,1,5],false⟩,⟨[0,2,4,3,5,1],false⟩,⟨[0,2,4,5,1,3],false⟩,⟨[0,2,4,5,3,1],false⟩,⟨[0,2,5,1,3,4],false⟩,⟨[0,2,5,1,4,3],false⟩,⟨[0,2,5,3,1,4],false⟩,⟨[0,2,5,3,4,1],false⟩,⟨[0,2,5,4,1,3],false⟩,⟨[0,2,5,4,3,1],false⟩,⟨[0,3,1,2,4,5],false⟩,⟨[0,3,1,2,5,4],false⟩,⟨[0,3,1,4,2,5],false⟩,⟨[0,3,1,4,5,2],false⟩,⟨[0,3,1,5,2,4],false⟩,⟨[0,3,1,5,4,2],false⟩,⟨[0,3,2,1,4,5],false⟩,⟨[0,3,2,1,5,4],false⟩,⟨[0,3,2,4,1,5],false⟩,⟨[0,3,2,4,5,1],false⟩,⟨[0,3,2,5,1,4],false⟩,⟨[0,3,2,5,4,1],false⟩,⟨[0,3,4,1,2,5],false⟩,⟨[0,3,4,1,5,2],false⟩,⟨[0,3,4,2,1,5],false⟩,⟨[0,3,4,2,5,1],false⟩,⟨[0,3,4,5,1,2],false⟩,⟨[0,3,4,5,2,1],false⟩,⟨[0,3,5,1,2,4],false⟩,⟨[0,3,5,1,4,2],false⟩,⟨[0,3,5,2,1,4],false⟩,⟨[0,3,5,2,4,1],false⟩,⟨[0,3,5,4,1,2],false⟩,⟨[0,3,5,4,2,1],false⟩,⟨[0,4,1,2,3,5],false⟩,⟨[0,4,1,2,5,3],false⟩,⟨[0,4,1,3,2,5],false⟩,⟨[0,4,1,3,5,2],false⟩,⟨[0,4,1,5,2,3],false⟩,⟨[0,4,1,5,3,2],false⟩,⟨[0,4,2,1,3,5],false⟩,⟨[0,4,2,1,5,3],false⟩,⟨[0,4,2,3,1,5],false⟩,⟨[0,4,2,3,5,1],false⟩,⟨[0,4,2,5,1,3],false⟩,⟨[0,4,2,5,3,1],false⟩,⟨[0,4,3,1,2,5],false⟩,⟨[0,4,3,1,5,2],false⟩,⟨[0,4,3,2,1,5],false⟩,⟨[0,4,3,2,5,1],false⟩,⟨[0,4,3,5,1,2],false⟩,⟨[0,4,3,5,2,1],false⟩,⟨[0,4,5,1,2,3],false⟩,⟨[0,4,5,1,3,2],false⟩,⟨[0,4,5,2,1,3],false⟩,⟨[0,4,5,2,3,1],false⟩,⟨[0,4,5,3,1,2],false⟩,⟨[0,4,5,3,2,1],false⟩,⟨[0,5,1,2,3,4],false⟩,⟨[0,5,1,2,4,3],false⟩,⟨[0,5,1,3,2,4],false⟩,⟨[0,5,1,3,4,2],false⟩,⟨[0,5,1,4,2,3],false⟩,⟨[0,5,1,4,3,2],false⟩,⟨[0,5,2,1,3,4],false⟩,⟨[0,5,2,1,4,3],false⟩,⟨[0,5,2,3,1,4],false⟩,⟨[0,5,2,3,4,1],false⟩,⟨[0,5,2,4,1,3],false⟩,⟨[0,5,2,4,3,1],false⟩,⟨[0,5,3,1,2,4],false⟩,⟨[0,5,3,1,4,2],false⟩,⟨[0,5,3,2,1,4],false⟩,⟨[0,5,3,2,4,1],false⟩,⟨[0,5,3,4,1,2],false⟩,⟨[0,5,3,4,2,1],false⟩,⟨[0,5,4,1,2,3],false⟩,⟨[0,5,4,1,3,2],false⟩,⟨[0,5,4,2,1,3],false⟩,⟨[0,5,4,2,3,1],false⟩,⟨[0,5,4,3,1,2],false⟩,⟨[0,5,4,3,2,1],false⟩],(.node 149403 (.node 149131 (.node 149130 .nil .nil) (.node 149147 .nil .nil)) (.node 219035 (.node 153499 .nil .nil) .nil))⟩
private theorem head0 : headOK b15 6 0=true := by decide +kernel
private theorem head1 : headOK b15 6 1=true := by decide +kernel
private theorem head2 : headOK b15 6 2=true := by decide +kernel
private theorem head3 : headOK b15 6 3=true := by decide +kernel
private theorem head4 : headOK b15 6 4=true := by decide +kernel
private theorem head5 : headOK b15 6 5=true := by decide +kernel
private theorem head6 : headOK b15 6 6=true := by decide +kernel
private theorem head7 : headOK b15 6 7=true := by decide +kernel
private theorem head8 : headOK b15 6 8=true := by decide +kernel
private theorem head9 : headOK b15 6 9=true := by decide +kernel
private theorem head10 : headOK b15 6 10=true := by decide +kernel
private theorem head11 : headOK b15 6 11=true := by decide +kernel
theorem ok15 : b15.covers 6=true := by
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
