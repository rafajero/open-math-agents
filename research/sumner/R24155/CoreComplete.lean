import Word5B00
import Word5B01
import Word5B02
import Word5B03
import Word6B00
import Word6B01
import Word6B02
import Word6B03
import Word6B04
import Word6B05
import Word6B06
import Word6B07
import Word6B08
import Word6B09
import Word6B10
import Word6B11
import Word6B12
import Word6B13
import Word6B14
import Word6B15
import Word6B16
import Word6B17
import Word6B18
import Word6B19
import Word6B20
import Word6B21
import Word6B22
import Word6B23
import Word6B24
import Word6B25
import Word6B26
import Word6B27
import Word6B28
import Word6B29
import Word6B30
import Word6B31
import Word6B32
import Word6B33
import Word6B34
import Word6B35
import Word6B36
import Word6B37
import Word6B38
import Word6B39
namespace Sumner.Round55
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem cores5 : ∀ E∈coreWords 4, ∃ i, coreID 5 i=true ∧ ∃ p : Move,p.valid 5 E (coreArcs i)=true := by
  apply slices (n:=4) (w:=96) (by decide) (by decide +kernel)
  intro i
  fin_cases i
  · exact readCore v5b0
  · exact readCore v5b1
  · exact readCore v5b2
  · exact readCore v5b3
theorem cores6 : ∀ E∈coreWords 5, ∃ i, coreID 6 i=true ∧ ∃ p : Move,p.valid 6 E (coreArcs i)=true := by
  apply slices (n:=40) (w:=96) (by decide) (by decide +kernel)
  intro i
  fin_cases i
  · exact readCore v6b0
  · exact readCore v6b1
  · exact readCore v6b2
  · exact readCore v6b3
  · exact readCore v6b4
  · exact readCore v6b5
  · exact readCore v6b6
  · exact readCore v6b7
  · exact readCore v6b8
  · exact readCore v6b9
  · exact readCore v6b10
  · exact readCore v6b11
  · exact readCore v6b12
  · exact readCore v6b13
  · exact readCore v6b14
  · exact readCore v6b15
  · exact readCore v6b16
  · exact readCore v6b17
  · exact readCore v6b18
  · exact readCore v6b19
  · exact readCore v6b20
  · exact readCore v6b21
  · exact readCore v6b22
  · exact readCore v6b23
  · exact readCore v6b24
  · exact readCore v6b25
  · exact readCore v6b26
  · exact readCore v6b27
  · exact readCore v6b28
  · exact readCore v6b29
  · exact readCore v6b30
  · exact readCore v6b31
  · exact readCore v6b32
  · exact readCore v6b33
  · exact readCore v6b34
  · exact readCore v6b35
  · exact readCore v6b36
  · exact readCore v6b37
  · exact readCore v6b38
  · exact readCore v6b39
end Sumner.Round55
