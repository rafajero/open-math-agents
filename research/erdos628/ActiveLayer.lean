import TwentyTwo
/- Erdős 628 P52. Rafael Jerônimo (@rafajero) with Codex.
   The neighbours linked to s by a triangle belong to every induced
   seven-chromatic subset of H, by Second.double and Second.locked. -/
namespace E628.ActiveLayer
open Finset E628.Block
variable {V : Type} (G : SimpleGraph V)
variable {W S H : Finset V} {v s x : V}

noncomputable def active (W : Finset V) (s : V) : Finset V := by
  classical
  exact W.filter fun x => G.Adj s x ∧ ∃ y ∈ W, G.Adj s y ∧ G.Adj y x

theorem mem : x ∈ active G W s ↔
    x ∈ W ∧ G.Adj s x ∧ ∃ y ∈ W, G.Adj s y ∧ G.Adj y x := by
  classical
  unfold active
  exact mem_filter

variable [DecidableEq V]
theorem sub (hs : S = nb G W v) (st : Stable G S)
    (he : H = W \ insert v S) (ss : s ∈ S) : active G W s ⊆ Second.layer G S H := by
  intro x hx
  obtain ⟨xw,sx,y,yw,sy,yx⟩ := (mem G).mp hx
  have xv : x ≠ v := by
    intro eq
    rw [eq] at yx
    have ys : y ∈ S := hs ▸ (nbMem G).mpr ⟨yw,yx.symm⟩
    exact st _ ss _ ys sy
  have xh : x ∈ H := by
    rw [he]
    exact mem_sdiff.mpr ⟨xw,fun h =>
      (mem_insert.mp h).elim xv (fun xs => st _ ss _ xs sx)⟩
  exact (Second.mem G).mpr ⟨xh,s,ss,sx⟩

variable [Fintype V]
theorem locked (rank : rk G W = 8) (ns : ¬ Split G W 6 3)
    (vw : v ∈ W) (hs : S = nb G W v) (st : Stable G S)
    (he : H = W \ insert v S) (rh : rk G H = 7) (ss : s ∈ S) :
    ∀ C ⊆ H, 7 ≤ rk G C → active G W s ⊆ C := by
  intro C ch rc x hx
  obtain ⟨xw,sx,y,yw,sy,yx⟩ := (mem G).mp hx
  have hy : y ∈ active G W s := (mem G).mpr ⟨yw,sy,x,xw,sx,yx.symm⟩
  have inc := sub G hs st he ss
  have drop := Second.double G rank ns vw hs st he rh (inc hx) (inc hy) yx.symm
  exact (Second.locked G ch rc drop).1

#print axioms active
#print axioms mem
#print axioms sub
#print axioms locked
end E628.ActiveLayer
