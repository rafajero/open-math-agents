import Batch18
namespace A000166.Quad.R18
open R13 R14 R15 R16 R17
def psPilot : List Point4 := [(14, 9, 17, 31)]
def livePilot : List Point4 := [(6278, 6741, 6785, 5935)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem okPilot : psPilot.all (atPoint (levels (leaf18 livePilot))) = true := by decide +kernel
end A000166.Quad.R18
