import Rim
import FirstEdge
/- Erdős 628 P54. Rafael Jerônimo (@rafajero) with Codex. -/
namespace E628.RimTriangle
open Finset E628.Block E628.Partners E628.Second E628.Escape
variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
variable {W : Finset V} {a : ℕ}
theorem existsTriangle (rank : rk G W = a + 2) (ha : 2 ≤ a) (ns : ¬ Split G W a 3) :
    ∃ T ⊆ W, G.IsClique (T : Set V) ∧ T.card = 3 := by
  obtain ⟨A,B,H,aw,bw,sa,sb,he,anti,sync,x,xl,y,yl,xy⟩ :=
    FirstEdge.findEdge G rank ha
  obtain ⟨_,_,big⟩ := Rim.edge G rank ha sa sb he anti aw bw sync ns xl yl xy
  obtain ⟨z,hz⟩ := card_pos.mp
    (show 0 < (common G (layer G B H) {x,y}).card by omega)
  have cl : G.IsClique (↑({x,y} : Finset V) : Set V) := by
    intro r hr t ht ne
    simp only [mem_coe,mem_insert,mem_singleton] at hr ht
    rcases hr with rfl|rfl <;> rcases ht with rfl|rfl <;>
      first | assumption | exact False.elim (ne rfl) | exact xy.symm
  have sub : layer G B H ⊆ W := fun _ h =>
    (show H ⊆ W from he ▸ sdiff_subset) (((Second.mem G).mp h).1)
  obtain ⟨zl,zp⟩ := mem_sdiff.mp ((commonMem G).mp hz).1
  exact ⟨_,insert_subset (sub zl) (insert_subset (sub xl) (singleton_subset_iff.mpr (sub yl))),
    cliqueAdd G cl hz, by rw [card_insert_of_notMem zp,card_pair xy.ne]⟩
#print axioms existsTriangle
end E628.RimTriangle
