import Join17
namespace A000166.Quad.R17
open R16 R13 R14 R15
def psFamily4 : List Point4 := [(18, 18, 0, 0), (9, 9, 9, 9), (18, 18, 0, 18), (27, 27, 27, 27), (31, 31, 31, 31)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem okFamily4 : psFamily4.all (atPoint (block17)) = true := by decide +kernel
end A000166.Quad.R17
