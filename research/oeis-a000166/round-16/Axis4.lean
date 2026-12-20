import Tables16
namespace A000166.Quad.R16
open R13 R14 R15
def psAxis4 : List Point4 := [(0, 28, 0, 0), (18, 0, 0, 0), (0, 16, 0, 0), (0, 29, 0, 0), (0, 0, 22, 0), (16, 0, 0, 0)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem okAxis4 : psAxis4.all (atPoint (preparedBlock allRows)) = true := by decide +kernel
end A000166.Quad.R16
