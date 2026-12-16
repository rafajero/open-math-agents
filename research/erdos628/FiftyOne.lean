import FarFive
/- Erdős 628 P49. Rafael Jerônimo (@rafajero) with Codex. -/
namespace E628.FiftyOne
open Finset E628.Block E628.Partners E628.Second E628.NoThird
variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
variable {W H S Q : Finset V} {v : V}
omit [Fintype V] in
theorem decompose (vw : v ∈ W) (hs : S = nb G W v) (he : H = W \ insert v S) :
    W.card = 1 + S.card + (layer G S H).card + (H \ layer G S H).card := by
  have sub : insert v S ⊆ W := insert_subset vw (fun _ h => ((nbMem G).mp (hs ▸ h)).1)
  have vs : v ∉ S := by
    rw [hs]
    exact fun h => (((nbMem G).mp h).2).ne rfl
  have a := card_sdiff_add_card_eq_card sub
  rw [← he,card_insert_of_notMem vs] at a
  have b := card_sdiff_add_card_eq_card (show layer G S H ⊆ H from
    fun _ h => ((Second.mem G).mp h).1)
  omega
theorem order (rank : rk G W = 8) (ns : ¬ Split G W 6 3)
    (cap : ∀ B ⊆ W, G.IsClique (B : Set V) → B.card ≤ 4)
    (vw : v ∈ W) (hs : S = nb G W v) (n : S.card = 11) (he : H = W \ insert v S)
    (ql : Q ⊆ layer G S H) (cq : G.IsClique (Q : Set V)) (four : Q.card = 4) :
    51 ≤ W.card := by
  have a := decompose G vw hs he
  have b := FarFive.far G rank ns cap vw hs n he ql cq four
  have c := ThirtyFour.large G rank ns cap vw hs n he ql cq four
  omega
#print axioms decompose
#print axioms order
end E628.FiftyOne
