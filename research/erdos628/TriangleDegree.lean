import TwentyOne
/- Erdős 628 P50. Rafael Jerônimo (@rafajero) with Codex. -/
namespace E628.TriangleDegree
open Finset E628.Block E628.Escape E628.Partners E628.Eight
variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
variable {W T : Finset V} {r u v b : V}
theorem triangle (rank : rk G W = 8) (ns : ¬ Split G W 6 3)
    (cap : ∀ D ⊆ W, G.IsClique (D : Set V) → D.card ≤ 4)
    (rw' : r ∈ W) (uw : u ∈ W) (vw : v ∈ W)
    (ru : G.Adj r u) (rv : G.Adj r v) (uv : G.Adj u v)
    (bound : ∀ x ∈ W, G.Adj r x → (∃ y ∈ W, G.Adj r y ∧ G.Adj y x) → x ∈ T) :
    21 ≤ T.card := by
  let P : Finset V := {r,u,v}
  have pw : P ⊆ W := insert_subset rw' (insert_subset uw (singleton_subset_iff.mpr vw))
  have cl : G.IsClique (↑P : Set V) := by
    intro a ha b hb ne
    simp only [P,mem_coe,mem_insert,mem_singleton] at ha hb
    rcases ha with rfl|rfl|rfl <;> rcases hb with rfl|rfl|rfl <;>
      first | assumption | exact False.elim (ne rfl) | exact ru.symm | exact rv.symm | exact uv.symm
  have sz : P.card = 3 := by simp [P,ru.ne,rv.ne,uv.ne]
  have lo := lowOutside G ns pw (show 3 ≤ rk G P by rw [clRank G cl,sz])
  have h := faceDegree G (a:=6) (by omega) (by decide) pw cl sz lo
  obtain ⟨z,hz⟩ := card_pos.mp (show 0 < (common G W P).card by omega)
  obtain ⟨zw,zp⟩ := mem_sdiff.mp ((commonMem G).mp hz).1
  have q := insert_subset zw pw
  have c := cliqueAdd G cl hz
  apply TwentyOne.incident G rank ns cap q c
    (by rw [card_insert_of_notMem zp,sz]) (show r ∈ insert z P by simp [P])
  intro x xw rx h
  obtain ⟨y,hy,e⟩ := h
  obtain ⟨ne,yq⟩ := mem_erase.mp hy
  exact bound x xw rx ⟨y,q yq,c (by simp [P]) yq ne.symm,e⟩

theorem stableBelow (rank : rk G W = 8) (ns : ¬ Split G W 6 3)
    (cap : ∀ D ⊆ W, G.IsClique (D : Set V) → D.card ≤ 4)
    (bw : b ∈ W) (small : (nb G W b).card < 21) : Stable G (nb G W b) := by
  intro u hu v hv uv
  obtain ⟨uw,bu⟩ := (nbMem G).mp hu
  obtain ⟨vw,bv⟩ := (nbMem G).mp hv
  exact small.not_ge (triangle G rank ns cap bw uw vw bu bv uv
    (fun _ xw bx _ => (nbMem G).mpr ⟨xw,bx⟩))

#print axioms triangle
#print axioms stableBelow
end E628.TriangleDegree
