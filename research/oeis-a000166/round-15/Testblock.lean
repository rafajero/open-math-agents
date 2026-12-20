import Blocks
namespace A000166.Quad.R15
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem testblock : block 14 8 30 32 = true := by decide +kernel
end A000166.Quad.R15
