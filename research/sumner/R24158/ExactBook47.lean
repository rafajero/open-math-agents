import Rows20
import Table47
import Forest036
open Digraph SumnerUniversalTournamentConjecture Sumner.Round55 Sumner.Round56
namespace Sumner.Round58
set_option maxRecDepth 100000
set_option maxHeartbeats 0
private def H13 : Forest := ⟨3,2052,3,B13⟩
private def H78 : Forest := ⟨3,10240,4,B78⟩
private def H918 : Forest := ⟨7,2306405967761246224,9,B918⟩
private def H1087 : Forest := ⟨7,2361183804393370159120,10,B1087⟩
private def H1169 : Forest := ⟨7,996436609024,11,B1169⟩
private def H1171 : Forest := ⟨7,996440803328,11,B1171⟩
private theorem r288362 : InPolar b47.arcs 288362 := by
  apply extraCut ⟨H1087,H13,19284411231016965⟩ false
  decide +kernel
private theorem r288363 : InPolar b47.arcs 288363 := by
  apply extraCut ⟨H1087,H78,20410311169316869⟩ false
  decide +kernel
private theorem r292730 : InPolar b47.arcs 292730 := by
  apply extraCut ⟨H1169,H13,19393360592765955⟩ false
  decide +kernel
private theorem r292731 : InPolar b47.arcs 292731 := by
  apply extraCut ⟨H1169,H78,20519260531065859⟩ false
  decide +kernel
private theorem r353898 : InPolar b47.arcs 353898 := by
  apply extraCut ⟨H918,H13,19284411231016965⟩ false
  decide +kernel
private theorem r353899 : InPolar b47.arcs 353899 := by
  apply extraCut ⟨H918,H78,20410311169316869⟩ false
  decide +kernel
private theorem r358266 : InPolar b47.arcs 358266 := by
  apply extraCut ⟨H1171,H13,19393359519025155⟩ false
  decide +kernel
private theorem r358267 : InPolar b47.arcs 358267 := by
  apply extraCut ⟨H1171,H78,20519259457325059⟩ false
  decide +kernel
private def additional := [288362,288363,292730,292731,353898,353899,358266,358267] ++ ([] : List Nat)
private theorem extra (j : Nat) (h : j∈additional) : InPolar b47.arcs j := by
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
open private ev checked from Table47
private theorem checked20 : check20 additional ev b47.rows=true := by decide +kernel
theorem rowBook47 (v : Nat) (hit : b47.rows.find v=some v) : AtFive b47.arcs v := by
  intro V _ _ G _ sz t lo ex
  exact entire ev checked checked20 (fun j hj => by intro U _ _ H _ s q pol; exact extra j hj H s q pol) (show b47.rows.find v=some v from hit) G sz t lo ex
end Sumner.Round58
