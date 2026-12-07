import Rows20
import Table59
open Digraph SumnerUniversalTournamentConjecture Sumner.Round55 Sumner.Round56
namespace Sumner.Round58
set_option maxRecDepth 100000
set_option maxHeartbeats 0
private def additional := [] ++ ([] : List Nat)
private theorem extra (j : Nat) (h : j∈additional) : InPolar b59.arcs j := by
  simp only [additional,List.append_nil,List.not_mem_nil] at h
open private part30 from Table59
private theorem checked20 : check20 additional part30.evidence part30.keys=true := by decide +kernel
theorem rowBook59 (v : Nat) (hit : b59.rows.find v=some v) : AtFive b59.arcs v := by
  intro V _ _ G _ sz t lo ex
  exact entire part30.evidence part30.checked checked20 (fun j hj => by intro U _ _ H _ s q pol; exact extra j hj H s q pol) (show part30.keys.find v=some v from hit) G sz t lo ex
end Sumner.Round58
