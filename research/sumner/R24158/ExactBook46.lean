import Rows20
import Table46
import Forest036
open Digraph SumnerUniversalTournamentConjecture Sumner.Round55 Sumner.Round56
namespace Sumner.Round58
set_option maxRecDepth 100000
set_option maxHeartbeats 0
private def H13 : Forest := ⟨3,2052,3,B13⟩
private def H53 : Forest := ⟨3,4196352,4,B53⟩
private def H918 : Forest := ⟨7,2306405967761246224,9,B918⟩
private def H1087 : Forest := ⟨7,2361183804393370159120,10,B1087⟩
private def H1169 : Forest := ⟨7,996436609024,11,B1169⟩
private def H1171 : Forest := ⟨7,996440803328,11,B1171⟩
private theorem r288362 : InPolar b46.arcs 288362 := by
  apply extraCut ⟨H1087,H53,20410311136811013⟩ false
  decide +kernel
private theorem r288363 : InPolar b46.arcs 288363 := by
  apply extraCut ⟨H1087,H13,20410311136811013⟩ false
  decide +kernel
private theorem r292730 : InPolar b46.arcs 292730 := by
  apply extraCut ⟨H1169,H53,20519260498560003⟩ false
  decide +kernel
private theorem r292731 : InPolar b46.arcs 292731 := by
  apply extraCut ⟨H1169,H13,20519260498560003⟩ false
  decide +kernel
private theorem r353898 : InPolar b46.arcs 353898 := by
  apply extraCut ⟨H918,H53,20410311136811013⟩ false
  decide +kernel
private theorem r353899 : InPolar b46.arcs 353899 := by
  apply extraCut ⟨H918,H13,20410311136811013⟩ false
  decide +kernel
private theorem r358266 : InPolar b46.arcs 358266 := by
  apply extraCut ⟨H1171,H53,20519259424819203⟩ false
  decide +kernel
private theorem r358267 : InPolar b46.arcs 358267 := by
  apply extraCut ⟨H1171,H13,20519259424819203⟩ false
  decide +kernel
private def additional := [288362,288363,292730,292731,353898,353899,358266,358267] ++ ([] : List Nat)
private theorem extra (j : Nat) (h : j∈additional) : InPolar b46.arcs j := by
  simp only [additional,List.append_nil,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · intro V _ _ G _ sz t pol; exact r288362 G sz t pol
  · intro V _ _ G _ sz t pol; exact r288363 G sz t pol
  · intro V _ _ G _ sz t pol; exact r292730 G sz t pol
  · intro V _ _ G _ sz t pol; exact r292731 G sz t pol
  · intro V _ _ G _ sz t pol; exact r353898 G sz t pol
  · intro V _ _ G _ sz t pol; exact r353899 G sz t pol
  · intro V _ _ G _ sz t pol; exact r358266 G sz t pol
  · intro V _ _ G _ sz t pol; exact r358267 G sz t pol
open private ev checked from Table46
private theorem checked20 : check20 additional ev b46.rows=true := by decide +kernel
theorem rowBook46 (v : Nat) (hit : b46.rows.find v=some v) : AtFive b46.arcs v := by
  intro V _ _ G _ sz t lo ex
  exact entire ev checked checked20 (fun j hj => by intro U _ _ H _ s q pol; exact extra j hj H s q pol) (show b46.rows.find v=some v from hit) G sz t lo ex
end Sumner.Round58
