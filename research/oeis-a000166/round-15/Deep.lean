import Blocks
namespace A000166.Quad.R15
open R13 R14
def psDeep : List Point4 := [(2, 31, 11, 35)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem okDeep : psDeep.all (atPoint block) = true := by decide +kernel
end A000166.Quad.R15
