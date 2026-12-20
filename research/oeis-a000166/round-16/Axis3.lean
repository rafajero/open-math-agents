import Tables16
namespace A000166.Quad.R16
open R13 R14 R15
def psAxis3 : List Point4 := [(0, 0, 0, 24), (0, 4, 0, 0), (0, 0, 9, 0), (0, 27, 0, 0), (0, 0, 0, 20), (19, 0, 0, 0), (0, 0, 14, 0)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem okAxis3 : psAxis3.all (atPoint (preparedBlock allRows)) = true := by decide +kernel
end A000166.Quad.R16
