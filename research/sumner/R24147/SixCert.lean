import Transport
import DoublePairs
import Repeated
open Finset Digraph SimpleGraph SumnerUniversalTournamentConjecture Sumner.Eight.Helpers Sumner.Seven.Repair
open private markCore highExists from SelectCore
open private fixed room survives from Families
namespace Sumner.Repeated
variable {P L V : Type} [Fintype P] [DecidableEq P] [Fintype L] [DecidableEq L]
    [Fintype V] [DecidableEq V]
variable {C : Digraph P} [DecidableRel C.Adj] {G : Digraph V} [DecidableRel G.Adj] {n : ℕ}

theorem selectSixCertified (tree : IsOrientedTree C) (key : L → P × Bool)
    (order : Fintype.card P+Fintype.card L=n) (host : Fintype.card V=2*n-2)
    (hk : Fintype.card L=6) (t : G.IsTournament) (hs : semi G (n-5))
    (cert : Certified key) : ∃ f : Copy C G, score C G key f=0 := by
  classical
  obtain ⟨pin,h⟩ := cert
  obtain ⟨v,hv⟩ := highExists (by omega) host t pin.2
  rcases h with h|⟨b,i,j,z,ij,iz,jz,h⟩
  · obtain ⟨f,root⟩ := rootedCore tree order (by omega) t hs pin.1 v
    refine ⟨f,(zero_iff_hall _).mpr (fun S => ?_)⟩
    by_contra! bad
    exact h S (readObstruction G key _ f.property order host (by omega) t hs pin (root ▸ hv) S bad).1
  · obtain ⟨f,root,safe⟩ := markCore tree order (by omega) t hs pin.1 v i j z ij iz jz
    refine ⟨f,(zero_iff_hall _).mpr (fun S => ?_)⟩
    by_contra! bad
    obtain ⟨o,tri⟩ := readObstruction G key _ f.property order host (by omega) t hs pin (root ▸ hv) S bad
    obtain ⟨d,hi,hj,hz⟩ := h S o
    exact safe (tri d b i j z ij iz jz hi hj hz)

end Sumner.Repeated
