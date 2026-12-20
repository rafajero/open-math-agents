import Join17
namespace A000166.Quad.R17
open R16 R13 R14 R15
def psFamily0 : List Point4 := [(24, 24, 24, 24), (18, 0, 18, 18), (18, 0, 18, 0)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem okFamily0 : psFamily0.all (atPoint (block17)) = true := by decide +kernel
end A000166.Quad.R17
