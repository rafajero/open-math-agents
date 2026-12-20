import Tables16
namespace A000166.Quad.R16
open R13 R14 R15
def psCacheLive : List Point4 := [(1, 13, 4, 9)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem okCacheLive : psCacheLive.all (atPoint (preparedBlock allRows)) = true := by decide +kernel
end A000166.Quad.R16
