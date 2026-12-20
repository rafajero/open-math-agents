import Join17
namespace A000166.Quad.R17
open R16 R13 R14 R15
def psFamily1 : List Point4 := [(0, 18, 18, 18), (0, 18, 0, 18), (0, 18, 18, 0), (22, 22, 22, 22), (16, 16, 16, 16)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem okFamily1 : psFamily1.all (atPoint (block17)) = true := by decide +kernel
end A000166.Quad.R17
