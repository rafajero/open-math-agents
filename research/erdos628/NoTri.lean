import Faces

/- Erdős 628 P26. Rafael Jerônimo (@rafajero) with Codex. -/
namespace E628.Faces
open Finset E628.Block
variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
variable {W A B : Finset V}

theorem noTri (rank : rk G W = 8) (ns : ¬ Split G W 6 3)
    (cap : ∀ D ⊆ W, G.IsClique (D : Set V) → D.card ≤ 4)
    (aw : A ⊆ W) (anti : ∀ u ∈ A, ∀ v ∈ B, ¬ G.Adj u v)
    (sz : (W \ (A ∪ B)).card ≤ 9) (lo : rk G A ≤ 2) :
    ∀ r ∈ A, ∀ u ∈ W, ∀ v ∈ W, G.Adj r u → G.Adj r v → ¬ G.Adj u v := by
  obtain ⟨f,hf,_,_⟩ := TihanySeparator.paint G (by decide : 0 < 2) univ (S:=A)
    (by simpa [rk] using lo)
  intro r ra u uw v vw ru rv uv
  have cut {x : V} (xw : x ∈ W) (xa : x ∉ A) (rx : G.Adj r x) :
      x ∈ W \ (A ∪ B) :=
    mem_sdiff.mpr ⟨xw,fun t => (mem_union.mp t).elim xa (fun b => anti r ra x b rx)⟩
  have pair {x : V} (xa : x ∈ A) (rx : G.Adj r x) (ux : G.Adj u x) : False := by
    have bound := pairTriangle G rank ns cap (aw ra) (aw xa) uw rx ru ux.symm
      (T:=W \ (A ∪ B)) (by
        intro y yw ry xy
        refine cut yw (fun ya => ?_) ry
        have d := hf _ ra _ xa rx
        have e := hf _ ra _ ya ry
        have g := hf _ xa _ ya xy
        omega)
    omega
  have bound := pairTriangle G rank ns cap (aw ra) uw vw ru rv uv
    (T:=W \ (A ∪ B)) (fun _ xw rx ux => cut xw (fun xa => pair xa rx ux) rx)
  omega

#print axioms noTri
end E628.Faces
