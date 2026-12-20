import Fused
namespace A000166.Quad.R15
open R13 R14
def psPre : List Point4 := [(0, 0, 1, 4), (0, 0, 0, 2), (0, 0, 0, 6), (21, 28, 10, 29)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem okPre : psPre.all (atPoint fused) = true := by decide +kernel
end A000166.Quad.R15
