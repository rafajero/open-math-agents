import Tables16
namespace A000166.Quad.R16
open R13 R14 R15
def psAxis0 : List Point4 := [(0, 0, 12, 0), (0, 0, 30, 0), (0, 0, 4, 0), (0, 5, 0, 0), (25, 0, 0, 0), (0, 0, 32, 0)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem okAxis0 : psAxis0.all (atPoint (preparedBlock allRows)) = true := by decide +kernel
end A000166.Quad.R16
