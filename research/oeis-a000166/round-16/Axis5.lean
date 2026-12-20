import Tables16
namespace A000166.Quad.R16
open R13 R14 R15
def psAxis5 : List Point4 := [(0, 0, 0, 0), (0, 0, 0, 25), (0, 34, 0, 0), (0, 17, 0, 0), (28, 0, 0, 0), (34, 0, 0, 0), (26, 0, 0, 0)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem okAxis5 : psAxis5.all (atPoint (preparedBlock allRows)) = true := by decide +kernel
end A000166.Quad.R16
