import Batch18
namespace A000166.Quad.R18
open R13 R14 R15 R16 R17
def psLiftBlock0 : List Point4 := [(12, 0, 24, 24), (12, 12, 12, 0), (12, 24, 12, 12), (24, 12, 24, 24), (24, 0, 24, 12)]
def liveLiftBlock0 : List Point4 := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem okLiftBlock0 : psLiftBlock0.all (atPoint (levels (leaf18 []))) = true := by decide +kernel
end A000166.Quad.R18
