import Tables16
namespace A000166.Quad.R16
open R13 R14 R15
def psAxis1 : List Point4 := [(0, 12, 0, 0), (0, 0, 0, 18), (0, 10, 0, 0), (0, 22, 0, 0), (0, 3, 0, 0), (35, 0, 0, 0)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem okAxis1 : psAxis1.all (atPoint (preparedBlock allRows)) = true := by decide +kernel
end A000166.Quad.R16
