import Band18
open Sumner.Round56
namespace Sumner.Round57
def boundaryOnly (w : Witness) := !fits w 4 && !fits w 13 && ([5,6,7,8,9,10,11,12] : List Nat).all (fits w)
def countBoundary : Evidence → Nat
  | .nil => 0
  | .node w l r => (boundaryOnly w).toNat + countBoundary l + countBoundary r
end Sumner.Round57
