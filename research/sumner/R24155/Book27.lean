import Sections
namespace Sumner.Round55
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
def b27 : Book := ⟨[(0,1),(0,2),(0,3),(1,4),(5,1)],[⟨[0,1,2,3,4,5],false⟩,⟨[0,1,3,2,4,5],false⟩],(.node 280474 (.node 149147 (.node 83595 (.node 18330 (.node 18075 (.node 18059 (.node 18058 .nil .nil) (.node 18074 .nil .nil)) (.node 18315 (.node 18314 .nil .nil) .nil)) (.node 22426 (.node 22410 (.node 18331 .nil .nil) (.node 22411 .nil .nil)) (.node 83594 (.node 22427 .nil .nil) .nil))) (.node 87946 (.node 83851 (.node 83611 (.node 83610 .nil .nil) (.node 83850 .nil .nil)) (.node 83867 (.node 83866 .nil .nil) .nil)) (.node 149130 (.node 87962 (.node 87947 .nil .nil) (.node 87963 .nil .nil)) (.node 149146 (.node 149131 .nil .nil) .nil)))) (.node 214923 (.node 153498 (.node 149403 (.node 149387 (.node 149386 .nil .nil) (.node 149402 .nil .nil)) (.node 153483 (.node 153482 .nil .nil) .nil)) (.node 214682 (.node 214666 (.node 153499 .nil .nil) (.node 214667 .nil .nil)) (.node 214922 (.node 214683 .nil .nil) .nil))) (.node 280202 (.node 219019 (.node 214939 (.node 214938 .nil .nil) (.node 219018 .nil .nil)) (.node 219035 (.node 219034 .nil .nil) .nil)) (.node 280219 (.node 280218 (.node 280203 .nil .nil) .nil) (.node 280459 (.node 280458 .nil .nil) .nil))))) (.node 293003 (.node 288938 (.node 284555 (.node 284314 (.node 284298 (.node 280475 .nil .nil) (.node 284299 .nil .nil)) (.node 284554 (.node 284315 .nil .nil) .nil)) (.node 288907 (.node 284571 (.node 284570 .nil .nil) (.node 288906 .nil .nil)) (.node 288923 (.node 288922 .nil .nil) .nil))) (.node 289211 (.node 289179 (.node 288955 (.node 288939 .nil .nil) (.node 289178 .nil .nil)) (.node 289195 (.node 289194 .nil .nil) .nil)) (.node 292762 (.node 292747 (.node 292746 .nil .nil) .nil) (.node 293002 (.node 292763 .nil .nil) .nil)))) (.node 350107 (.node 293275 (.node 293035 (.node 293019 (.node 293018 .nil .nil) (.node 293034 .nil .nil)) (.node 293274 (.node 293051 .nil .nil) .nil)) (.node 350090 (.node 293291 (.node 293290 .nil .nil) (.node 293307 .nil .nil)) (.node 350106 (.node 350091 .nil .nil) .nil))) (.node 358587 (.node 358555 (.node 358539 (.node 358538 .nil .nil) (.node 358554 .nil .nil)) (.node 358571 (.node 358570 .nil .nil) .nil)) (.node 358826 (.node 358811 (.node 358810 .nil .nil) .nil) (.node 358843 (.node 358827 .nil .nil) .nil))))))⟩
private theorem head0 : headOK b27 6 0=true := by decide +kernel
private theorem head1 : headOK b27 6 1=true := by decide +kernel
private theorem head2 : headOK b27 6 2=true := by decide +kernel
private theorem head3 : headOK b27 6 3=true := by decide +kernel
private theorem head4 : headOK b27 6 4=true := by decide +kernel
private theorem head5 : headOK b27 6 5=true := by decide +kernel
private theorem head6 : headOK b27 6 6=true := by decide +kernel
private theorem head7 : headOK b27 6 7=true := by decide +kernel
private theorem head8 : headOK b27 6 8=true := by decide +kernel
private theorem head9 : headOK b27 6 9=true := by decide +kernel
private theorem head10 : headOK b27 6 10=true := by decide +kernel
private theorem head11 : headOK b27 6 11=true := by decide +kernel
theorem ok27 : b27.covers 6=true := by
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
