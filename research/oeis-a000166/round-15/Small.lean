import Fused
namespace A000166.Quad.R15
open R13
def check12 (a b c d : ℕ) :=
  checkChildren 12 3 a b c d (pack 3 rules36) fused
def prefixes : List Point4 := [(3,10,4,6),(3,10,10,0),(4,5,0,1),(7,11,3,7),
    (10,5,9,4),(10,11,0,1),(4,8,11,6),(7,5,9,7),(7,11,9,1),(4,5,8,3)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem small_ok : prefixes.all (atPoint check12) = true := by decide +kernel
end A000166.Quad.R15
