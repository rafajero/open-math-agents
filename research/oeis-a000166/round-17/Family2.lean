import Join17
namespace A000166.Quad.R17
open R16 R13 R14 R15
def psFamily2 : List Point4 := [(18, 18, 18, 18), (0, 0, 18, 18), (21, 21, 21, 21), (13, 13, 13, 13), (4, 4, 4, 4)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem okFamily2 : psFamily2.all (atPoint (block17)) = true := by decide +kernel
end A000166.Quad.R17
