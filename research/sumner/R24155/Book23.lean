import Sections
namespace Sumner.Round55
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
def b23 : Book := ⟨[(0,1),(0,2),(3,0),(4,0),(5,1)],[⟨[0,1,2,3,4,5],false⟩,⟨[0,1,2,4,3,5],false⟩],(.node 284298 (.node 149147 (.node 83595 (.node 22154 (.node 18075 (.node 18059 (.node 18058 .nil .nil) (.node 18074 .nil .nil)) (.node 18331 (.node 18330 .nil .nil) .nil)) (.node 22426 (.node 22170 (.node 22155 .nil .nil) (.node 22171 .nil .nil)) (.node 83594 (.node 22427 .nil .nil) .nil))) (.node 87706 (.node 83867 (.node 83611 (.node 83610 .nil .nil) (.node 83866 .nil .nil)) (.node 87691 (.node 87690 .nil .nil) .nil)) (.node 149130 (.node 87962 (.node 87707 .nil .nil) (.node 87963 .nil .nil)) (.node 149146 (.node 149131 .nil .nil) .nil)))) (.node 214939 (.node 153498 (.node 153227 (.node 149403 (.node 149402 .nil .nil) (.node 153226 .nil .nil)) (.node 153243 (.node 153242 .nil .nil) .nil)) (.node 214682 (.node 214666 (.node 153499 .nil .nil) (.node 214667 .nil .nil)) (.node 214938 (.node 214683 .nil .nil) .nil))) (.node 280202 (.node 218779 (.node 218763 (.node 218762 .nil .nil) (.node 218778 .nil .nil)) (.node 219035 (.node 219034 .nil .nil) .nil)) (.node 280219 (.node 280218 (.node 280203 .nil .nil) .nil) (.node 280475 (.node 280474 .nil .nil) .nil))))) (.node 349834 (.node 288938 (.node 288395 (.node 284570 (.node 284314 (.node 284299 .nil .nil) (.node 284315 .nil .nil)) (.node 288394 (.node 284571 .nil .nil) .nil)) (.node 288651 (.node 288411 (.node 288410 .nil .nil) (.node 288650 .nil .nil)) (.node 288667 (.node 288666 .nil .nil) .nil))) (.node 289211 (.node 289179 (.node 288955 (.node 288939 .nil .nil) (.node 289178 .nil .nil)) (.node 289195 (.node 289194 .nil .nil) .nil)) (.node 293290 (.node 292763 (.node 292762 .nil .nil) .nil) (.node 293307 (.node 293291 .nil .nil) .nil)))) (.node 354474 (.node 353931 (.node 350106 (.node 349850 (.node 349835 .nil .nil) (.node 349851 .nil .nil)) (.node 353930 (.node 350107 .nil .nil) .nil)) (.node 354187 (.node 353947 (.node 353946 .nil .nil) (.node 354186 .nil .nil)) (.node 354203 (.node 354202 .nil .nil) .nil))) (.node 354747 (.node 354715 (.node 354491 (.node 354475 .nil .nil) (.node 354714 .nil .nil)) (.node 354731 (.node 354730 .nil .nil) .nil)) (.node 358826 (.node 358299 (.node 358298 .nil .nil) .nil) (.node 358843 (.node 358827 .nil .nil) .nil))))))⟩
private theorem head0 : headOK b23 6 0=true := by decide +kernel
private theorem head1 : headOK b23 6 1=true := by decide +kernel
private theorem head2 : headOK b23 6 2=true := by decide +kernel
private theorem head3 : headOK b23 6 3=true := by decide +kernel
private theorem head4 : headOK b23 6 4=true := by decide +kernel
private theorem head5 : headOK b23 6 5=true := by decide +kernel
private theorem head6 : headOK b23 6 6=true := by decide +kernel
private theorem head7 : headOK b23 6 7=true := by decide +kernel
private theorem head8 : headOK b23 6 8=true := by decide +kernel
private theorem head9 : headOK b23 6 9=true := by decide +kernel
private theorem head10 : headOK b23 6 10=true := by decide +kernel
private theorem head11 : headOK b23 6 11=true := by decide +kernel
theorem ok23 : b23.covers 6=true := by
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
