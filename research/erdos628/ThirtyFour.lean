import OuterFive
import FirstPair
/- Erdős 628 P48. Rafael Jerônimo (@rafajero) with Codex. -/
namespace E628.ThirtyFour
open Finset E628.Block E628.Partners E628.Second E628.NoThird
variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
variable {W H S Q : Finset V} {v : V}
theorem large (rank : rk G W = 8) (ns : ¬ Split G W 6 3)
    (cap : ∀ B ⊆ W, G.IsClique (B : Set V) → B.card ≤ 4)
    (vw : v ∈ W) (hs : S = nb G W v) (n : S.card = 11) (he : H = W \ insert v S)
    (ql : Q ⊆ layer G S H) (cq : G.IsClique (Q : Set V)) (four : Q.card = 4) :
    34 ≤ (layer G S H).card := by
  exact SixPairs.sum G (eleven G rank ns cap vw hs n he) ql cq four (m:=5)
    (fun _ tq two => OuterFive.profile G rank ns cap vw hs (by omega) he ql cq four tq two)
#print axioms large
end E628.ThirtyFour
