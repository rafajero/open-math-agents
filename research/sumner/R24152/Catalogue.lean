import Table0
import Table1
import Table2
import Table3
import Table4
import Table5
import Table6
import Table7
import Table8
set_option maxRecDepth 100000
set_option maxHeartbeats 0
open Finset
namespace Sumner.Round52
def entries2 : List Entry := [row40, row57, row60, row61, row62, row63, row69, row78, row80, row81, row82, row83, row87, row88, row89, row91, row92, row93, row110, row113, row114, row115, row116, row119, row121, row122, row123, row124, row125, row126, row127, row129, row130, row131, row132, row133, row134]
theorem cover2 : pool 2 6 ⊆ (entries2.map Entry.tag).toFinset := by decide +kernel
def entries3 : List Entry := [row15, row23, row25, row26, row27, row29, row33, row34, row35, row37, row38, row39, row48, row50, row51, row52, row53, row54, row55, row56, row58, row59, row64, row66, row67, row68, row73, row74, row75, row76, row77, row79, row85, row86, row90, row101, row103, row104, row105, row106, row107, row108, row109, row111, row112, row117, row118, row120, row128]
theorem cover3 : pool 3 6 ⊆ (entries3.map Entry.tag).toFinset := by decide +kernel
def entries4 : List Entry := [row4, row7, row8, row9, row10, row12, row13, row14, row18, row19, row20, row21, row22, row24, row28, row31, row32, row36, row43, row44, row45, row46, row47, row49, row65, row71, row72, row84, row96, row97, row98, row99, row100, row102]
theorem cover4 : pool 4 6 ⊆ (entries4.map Entry.tag).toFinset := by decide +kernel
def entries5 : List Entry := [row0, row1, row2, row3, row5, row6, row11, row16, row17, row30, row41, row42, row70, row94, row95]
theorem cover5 : pool 5 6 ⊆ (entries5.map Entry.tag).toFinset := by decide +kernel
end Sumner.Round52
