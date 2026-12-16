import CoreIntersection
/- Erdős 628 P43. Rafael Jerônimo (@rafajero) with Codex.
   Interface under the minimal graph assumptions only. -/
namespace E628.CoreProfile
open Finset E628.Block E628.Partners E628.Second E628.CoreClass E628.NoThird E628.CoreIntersection
variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
variable {W S H : Finset V} {v x y : V}

theorem profile (rank : rk G W = 8) (ns : ¬ Split G W 6 3)
    (cap : ∀ D ⊆ W, G.IsClique (D : Set V) → D.card ≤ 4) (mn : Eight.Minimal W)
    (vw : v ∈ W) (hs : S = nb G W v) (small : S.card ≤ 14) (he : H = W \ insert v S)
    (xl : x ∈ layer G S H) (yl : y ∈ layer G S H) (xy : G.Adj x y) :
    let L := layer G S H
    let P := common G L {x,y}
    rk G H = 7 ∧ rk G (H \ {x}) = 6 ∧ rk G (H \ {x,y}) = 5 ∧
    12 ≤ (nb G L x).card ∧ 5 ≤ P.card ∧
    (∀ C ⊆ H, 7 ≤ rk G C → x ∈ C ∧ y ∈ C ∧ P ⊆ C ∧ rk G (C \ {x,y}) = 5) ∧
    (∀ f : V → ℕ, Proper G (H \ {x,y}) f → ((H \ {x,y}).image f).card ≤ 5 →
      (H \ {x,y}).image f ⊆ P.image f) ∧
    (∀ u ∈ H, (∀ D ⊆ H \ {x}, Critical G D 6 → u ∈ D) ↔ u ∈ nb G L x) ∧
    (S.card = 11 ∨ Linear G L → ∀ z ∈ H \ {x,y},
      rk G ((H \ {x,y}) \ {z}) = 5 ∧ ∃ D ⊆ H \ {x,y}, Critical G D 5 ∧ z ∉ D) := by
  intro L P
  have st := Degree.stableBelow G rank ns cap vw (by rw [← hs]; omega)
  rw [← hs] at st
  have rh := Second.outside G rank ns cap mn vw hs st he
  have xh := ((Second.mem G).mp xl).1
  have yh := ((Second.mem G).mp yl).1
  have drop := Second.double G rank ns vw hs st he rh xl yl xy
  have rx : rk G (H \ {x}) = 6 := by
    have s := runion G {x} (H \ {x})
    rw [union_sdiff_of_subset (singleton_subset_iff.mpr xh)] at s
    have a : rk G {x} ≤ 1 := stableLow G (by simp [Stable])
    have b : rk G {y} ≤ 1 := stableLow G (by simp [Stable])
    have cov : H \ {x} ⊆ {y} ∪ (H \ {x,y}) := by
      intro w hw
      simp only [mem_insert,mem_sdiff,mem_singleton,mem_union] at hw ⊢
      tauto
    have c := (rmono G cov).trans (runion G _ _)
    omega
  obtain ⟨sz,co,pal⟩ := CoreClass.edge G rank ns vw hs st he rh xl yl xy
  refine ⟨rh,rx,drop,Second.dense G rank ns cap vw hs st he xl yl xy,sz,?_,pal,?_,?_⟩
  · intro C ch rc
    obtain ⟨a,b⟩ := locked G ch rc drop
    exact ⟨a,b,co C ch rc⟩
  · intro u uh
    rw [meetSix G rank ns vw hs st he rh xh uh,nbMem]
    exact ⟨fun h => h.2,fun h => ⟨xl,h⟩⟩
  · intro alt z zh
    have lin : Linear G L := alt.elim (fun n => eleven G rank ns cap vw hs n he) id
    obtain ⟨D,d,c,m⟩ := avoidOne G rank hs st he rh lin xh yh xy zh
    refine ⟨?_,D,d,c,m⟩
    have sub : D ⊆ (H \ {x,y}) \ {z} :=
      fun _ h => mem_sdiff.mpr ⟨d h,fun e => m ((mem_singleton.mp e) ▸ h)⟩
    exact le_antisymm ((rmono G sdiff_subset).trans_eq drop) (c.1.ge.trans (rmono G sub))
#print axioms profile
end E628.CoreProfile
