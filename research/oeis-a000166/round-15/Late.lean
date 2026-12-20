import Lanes
namespace A000166.Quad.R15
open R13 R14
def psLate : List Point4 := [(7202, 1615, 443, 3347), (5262, 3913, 3812, 3347), (3691, 5268, 1347, 1639), (5998, 3632, 1306, 4570), (603, 6693, 1393, 4657), (6984, 677, 5174, 5895), (445, 5701, 2486, 1534), (5682, 4978, 4195, 4390)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem okLate : checkBatch psLate = true := by decide +kernel
end A000166.Quad.R15
