import ActiveLayer
/- Erdős 628 P52. Rafael Jerônimo (@rafajero) with Codex. -/
namespace E628.CommonCore
open Finset E628.Block E628.Partners E628.Second E628.ActiveLayer
variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
variable {W H S : Finset V} {v x y : V}
theorem fixed (rank : rk G W = 8) (ns : ¬ Split G W 6 3)
    (cap : ∀ B ⊆ W, G.IsClique (B : Set V) → B.card ≤ 4)
    (vw : v ∈ W) (hs : S = nb G W v) (st : Stable G S) (he : H = W \ insert v S)
    (rh : rk G H = 7) (xl : x ∈ layer G S H) (yl : y ∈ layer G S H) (xy : G.Adj x y) :
    ∃ s ∈ S, G.Adj s x ∧ G.Adj s y ∧ 23 ≤ (nb G W s).card ∧
      22 ≤ (active G W s).card ∧ active G W s ⊆ layer G S H ∧
      ∀ C ⊆ H, 7 ≤ rk G C → active G W s ⊆ C := by
  obtain ⟨s,ss,sx,sy⟩ := shared G rank ns vw hs st he xl yl xy
  have hw : H ⊆ W := he ▸ sdiff_subset
  obtain ⟨sw,vs⟩ := (nbMem G).mp (hs ▸ ss)
  have a : 22 ≤ (active G W s).card :=
    TwentyTwo.triangle G rank ns cap sw (hw ((Second.mem G).mp xl).1)
      (hw ((Second.mem G).mp yl).1) sx sy xy
      (fun _ w e j => (ActiveLayer.mem G).mpr ⟨w,e,j⟩)
  have b := ActiveLayer.sub G hs st he ss
  refine ⟨s,ss,sx,sy,?_,a,b,ActiveLayer.locked G rank ns vw hs st he rh ss⟩
  have sub : insert v (active G W s) ⊆ nb G W s := by
    apply insert_subset ((nbMem G).mpr ⟨vw,vs.symm⟩)
    intro t ht
    obtain ⟨tw,e,_⟩ := (ActiveLayer.mem G).mp ht
    exact (nbMem G).mpr ⟨tw,e⟩
  have h := card_le_card sub
  have no : v ∉ active G W s := fun e => (mem_sdiff.mp
    (mem_sdiff.mp (FirstPair.layerSub G he (b e))).1).2 (mem_singleton_self _)
  rw [card_insert_of_notMem no] at h
  omega
#print axioms fixed
end E628.CommonCore
