import Rows20
import Table48
import Forest146
open Digraph SumnerUniversalTournamentConjecture Sumner.Round55 Sumner.Round56
namespace Sumner.Round58
set_option maxRecDepth 100000
set_option maxHeartbeats 0
private def H3 : Forest := ⟨0,0,0,B3⟩
private def H4644 : Forest := ⟨10,162259315515430175242283462428672,11,B4644⟩
private def H4645 : Forest := ⟨10,158495011245340525892540041216,11,B4645⟩
private def H4646 : Forest := ⟨10,39691454870771309457323329552,10,B4646⟩
private def H4647 : Forest := ⟨10,39691452511893911031714416656,10,B4647⟩
private def H4673 : Forest := ⟨10,68474602372723499862016,11,B4673⟩
private def H4674 : Forest := ⟨10,68474890603099651573760,11,B4674⟩
private def H4675 : Forest := ⟨10,39691452509587506060389779456,11,B4675⟩
private def H4676 : Forest := ⟨10,68474890603099647379460,11,B4676⟩
private theorem r288362 : InPolar b48.arcs 288362 := by
  apply extraCut ⟨H4644,H3,3630769966818312⟩ false
  decide +kernel
private theorem r288363 : InPolar b48.arcs 288363 := by
  apply extraCut ⟨H4646,H3,11403111605245957⟩ false
  decide +kernel
private theorem r292730 : InPolar b48.arcs 292730 := by
  apply extraCut ⟨H4673,H3,3739719328567302⟩ false
  decide +kernel
private theorem r292731 : InPolar b48.arcs 292731 := by
  apply extraCut ⟨H4675,H3,11512060966994947⟩ false
  decide +kernel
private theorem r353898 : InPolar b48.arcs 353898 := by
  apply extraCut ⟨H4645,H3,3630769966818312⟩ false
  decide +kernel
private theorem r353899 : InPolar b48.arcs 353899 := by
  apply extraCut ⟨H4647,H3,11403111605245957⟩ false
  decide +kernel
private theorem r358266 : InPolar b48.arcs 358266 := by
  apply extraCut ⟨H4674,H3,3739718254826502⟩ false
  decide +kernel
private theorem r358267 : InPolar b48.arcs 358267 := by
  apply extraCut ⟨H4676,H3,3739718254826502⟩ false
  decide +kernel
private def additional := [288362,288363,292730,292731,353898,353899,358266,358267] ++ ([] : List Nat)
private theorem extra (j : Nat) (h : j∈additional) : InPolar b48.arcs j := by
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
open private ev checked from Table48
private theorem checked20 : check20 additional ev b48.rows=true := by decide +kernel
theorem rowBook48 (v : Nat) (hit : b48.rows.find v=some v) : AtFive b48.arcs v := by
  intro V _ _ G _ sz t lo ex
  exact entire ev checked checked20 (fun j hj => by intro U _ _ H _ s q pol; exact extra j hj H s q pol) (show b48.rows.find v=some v from hit) G sz t lo ex
end Sumner.Round58
