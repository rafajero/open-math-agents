import Tables16
namespace A000166.Quad.R16
open R13 R14 R15
def psCacheDense : List Point4 := [(8, 8, 4, 32)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem okCacheDense : psCacheDense.all (atPoint (preparedBlock allRows)) = true := by decide +kernel
end A000166.Quad.R16
