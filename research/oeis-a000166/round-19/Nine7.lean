import Batch18
namespace A000166.Quad.R19
open R13 R14 R15 R16 R17 R18
def ns7 : List Point4 := [(18, 18, 9, 0), (27, 9, 27, 27), (9, 0, 27, 18), (9, 27, 0, 27), (0, 18, 27, 0), (27, 9, 27, 9), (27, 27, 9, 9), (9, 18, 0, 27), (27, 0, 0, 9), (9, 18, 18, 9), (0, 0, 27, 9), (27, 9, 0, 18), (9, 27, 0, 0)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem ns7_ok : ns7.all (atPoint (levels (leaf18 []))) = true := by decide +kernel
end A000166.Quad.R19
