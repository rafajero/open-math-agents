import SixPairs
import Mark
import PinFour
/- Erdős 628 P48. Rafael Jerônimo (@rafajero) with Codex. -/
namespace E628.FirstPair
open Finset E628.Block E628.Partners E628.Second E628.NoThird E628.UniformCut
variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
variable {W H S Q T : Finset V} {v : V}

omit [Fintype V] in
theorem layerSub (he : H = W \ insert v S) : layer G S H ⊆ (W \ {v}) \ S := by
  intro q h
  have a := ((Second.mem G).mp h).1
  rw [he] at a
  simp only [mem_sdiff,mem_singleton,mem_insert] at a ⊢
  tauto

theorem lower (rank : rk G W = 8) (ns : ¬ Split G W 6 3)
    (cap : ∀ B ⊆ W, G.IsClique (B : Set V) → B.card ≤ 4)
    (vw : v ∈ W) (hs : S = nb G W v) (small : S.card ≤ 14) (he : H = W \ insert v S)
    (ql : Q ⊆ layer G S H) (cq : G.IsClique (Q : Set V)) (four : Q.card = 4)
    (tq : T ⊆ Q) (two : T.card = 2) : 5 ≤ (common G S T).card := by
  have sub := ql.trans (layerSub G he)
  obtain ⟨_,_,pairs⟩ := Blocks.bounds G rank ns cap vw hs small sub cq four (by
    intro x hx
    obtain ⟨_,a,p,e⟩ := (Second.mem G).mp (ql hx)
    exact ⟨a,p,e.symm⟩)
  obtain ⟨x,y,_,rfl⟩ := card_eq_two.mp two
  have a := pairs x (tq (by simp)) y (tq (by simp))
  have inc : S \ (holes G S x ∪ holes G S y) ⊆ common G S {x,y} := by
    intro z hz
    obtain ⟨m,no⟩ := mem_sdiff.mp hz
    apply (commonMem G).mpr
    refine ⟨mem_sdiff.mpr ⟨m,fun h => (mem_sdiff.mp (sub (tq h))).2 m⟩,?_⟩
    intro u hu
    by_contra b
    have h := (holeMem G).mpr ⟨m,fun e => b e.symm⟩
    rcases mem_insert.mp hu with rfl|j
    · exact no (mem_union_left _ h)
    rw [mem_singleton.mp j] at h
    exact no (mem_union_right _ h)
  apply le_trans _ (card_le_card inc)
  have b := card_sdiff_add_card_inter S (holes G S x ∪ holes G S y)
  have h := card_le_card (inter_subset_right (s₁:=S) (s₂:=holes G S x ∪ holes G S y))
  omega
#print axioms layerSub
#print axioms lower
end E628.FirstPair
