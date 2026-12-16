import Point
import Connect

/- Erdős 628 P32. Rafael Jerônimo (@rafajero) with Codex.
   The minimum-order condition is Eight.Minimal, over all graphs
   in the profile. The neighbourhood is taken inside W. -/
namespace E628.Degree
open Finset E628.Block E628.Partners E628.Eight
variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
variable {W : Finset V} {b : V}

/-- Below degree fifteen every neighbourhood is stable, even without
the minimum-order assumption. -/
theorem stableBelow (rank : rk G W = 8) (ns : ¬ Split G W 6 3)
    (cap : ∀ D ⊆ W, G.IsClique (D : Set V) → D.card ≤ 4)
    (bw : b ∈ W) (small : (nb G W b).card < 15) : Stable G (nb G W b) := by
  intro u hu v hv uv
  obtain ⟨uw,bu⟩ := (nbMem G).mp hu
  obtain ⟨vw,bv⟩ := (nbMem G).mp hv
  exact small.not_ge (Faces.triangle G rank ns cap bw uw vw bu bv uv
    (fun _ xw bx _ => (nbMem G).mpr ⟨xw,bx⟩))

/-- A counterexample of minimum order in the profile has minimum
degree at least eleven. -/
theorem eleven (rank : rk G W = 8) (ns : ¬ Split G W 6 3)
    (cap : ∀ D ⊆ W, G.IsClique (D : Set V) → D.card ≤ 4) (mn : Minimal W) :
    ∀ b ∈ W, 11 ≤ (nb G W b).card := by
  intro b bw
  by_contra! bad
  have small : (nb G W b).card ≤ 10 := by omega
  have critical : Critical G W 8 :=
    ⟨rank,fun x hx => (smallerCritical G rank ns cap mn x hx).trans_eq rank⟩
  have degree := minDegree G critical bw
  have big : 7 ≤ (nb G W b).card := by omega
  have rankX : rk G (W \ {b}) = 7 := by
    have h := eraseRank G critical bw
    have eq : W \ {b} = W.erase b := by
      ext z
      simp only [mem_sdiff,mem_singleton,mem_erase]
      tauto
    rw [eq]
    omega
  have sx : nb G W b ⊆ W \ {b} := by
    intro x hx
    obtain ⟨xw,e⟩ := (nbMem G).mp hx
    exact mem_sdiff.mpr ⟨xw,fun h => e.ne.symm (mem_singleton.mp h)⟩
  have st := stableBelow G rank ns cap bw (by omega)
  have full := Point.pointFull G (b:=b) rank
  have flex := Wide.byPoint G ns bw full
  have m5 := Point.pointReady G rank ns bw rankX.ge flex small
  exact (Connect.blocked G ns cap mn sdiff_subset sx big small rankX.le st flex full).1 m5

#print axioms stableBelow
#print axioms eleven
end E628.Degree
