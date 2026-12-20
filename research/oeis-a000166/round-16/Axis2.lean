import Tables16
namespace A000166.Quad.R16
open R13 R14 R15
def psAxis2 : List Point4 := [(0, 18, 0, 0), (0, 0, 18, 0), (33, 0, 0, 0), (0, 30, 0, 0), (1, 0, 0, 0), (7, 0, 0, 0)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem okAxis2 : psAxis2.all (atPoint (preparedBlock allRows)) = true := by decide +kernel
end A000166.Quad.R16
