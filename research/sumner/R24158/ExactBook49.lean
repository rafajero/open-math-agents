import Rows20
import Table49
import Forest169
open Digraph SumnerUniversalTournamentConjecture Sumner.Round55 Sumner.Round56
namespace Sumner.Round58
set_option maxRecDepth 100000
set_option maxHeartbeats 0
private def H3 : Forest := ⟨0,0,0,B3⟩
private def H4646 : Forest := ⟨10,39691454870771309457323329552,10,B4646⟩
private def H4647 : Forest := ⟨10,39691452511893911031714416656,10,B4647⟩
private def H4675 : Forest := ⟨10,39691452509587506060389779456,11,B4675⟩
private def H4676 : Forest := ⟨10,68474890603099647379460,11,B4676⟩
private def H5396 : Forest := ⟨10,198070408646844648377230034960,11,B5396⟩
private def H5397 : Forest := ⟨10,198070406287967249951621122064,11,B5397⟩
private def H5412 : Forest := ⟨10,198070406285660844980296484864,11,B5412⟩
private def H5413 : Forest := ⟨10,198070406285660844980300679168,11,B5413⟩
private theorem r288362 : InPolar b49.arcs 288362 := by
  apply extraCut ⟨H4646,H3,10277211699451909⟩ false
  decide +kernel
private theorem r288363 : InPolar b49.arcs 288363 := by
  apply extraCut ⟨H5396,H3,11403111637751813⟩ false
  decide +kernel
private theorem r292730 : InPolar b49.arcs 292730 := by
  apply extraCut ⟨H4675,H3,10386161061200899⟩ false
  decide +kernel
private theorem r292731 : InPolar b49.arcs 292731 := by
  apply extraCut ⟨H5412,H3,11512060999500803⟩ false
  decide +kernel
private theorem r353898 : InPolar b49.arcs 353898 := by
  apply extraCut ⟨H4647,H3,10277211699451909⟩ false
  decide +kernel
private theorem r353899 : InPolar b49.arcs 353899 := by
  apply extraCut ⟨H5397,H3,11403111637751813⟩ false
  decide +kernel
private theorem r358266 : InPolar b49.arcs 358266 := by
  apply extraCut ⟨H4676,H3,2613818349032454⟩ false
  decide +kernel
private theorem r358267 : InPolar b49.arcs 358267 := by
  apply extraCut ⟨H5413,H3,11512059925760003⟩ false
  decide +kernel
private def additional := [288362,288363,292730,292731,353898,353899,358266,358267] ++ ([] : List Nat)
private theorem extra (j : Nat) (h : j∈additional) : InPolar b49.arcs j := by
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
open private ev checked from Table49
private theorem checked20 : check20 additional ev b49.rows=true := by decide +kernel
theorem rowBook49 (v : Nat) (hit : b49.rows.find v=some v) : AtFive b49.arcs v := by
  intro V _ _ G _ sz t lo ex
  exact entire ev checked checked20 (fun j hj => by intro U _ _ H _ s q pol; exact extra j hj H s q pol) (show b49.rows.find v=some v from hit) G sz t lo ex
end Sumner.Round58
