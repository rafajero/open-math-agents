import Join17
namespace A000166.Quad.R17
open R16 R13 R14 R15
def psFamily3 : List Point4 := [(6, 6, 6, 6), (18, 0, 0, 18), (18, 18, 18, 0), (3, 3, 3, 3), (34, 34, 34, 34)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem okFamily3 : psFamily3.all (atPoint (block17)) = true := by decide +kernel
end A000166.Quad.R17
