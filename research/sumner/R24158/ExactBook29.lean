import Rows20
import Table29
open Digraph SumnerUniversalTournamentConjecture Sumner.Round55 Sumner.Round56
namespace Sumner.Round58
set_option maxRecDepth 100000
set_option maxHeartbeats 0
private def additional := [] ++ ([] : List Nat)
private theorem extra (j : Nat) (h : j∈additional) : InPolar b29.arcs j := by
  simp only [additional,List.append_nil,List.not_mem_nil] at h
open private ev checked from Table29
private theorem checked20 : check20 additional ev b29.rows=true := by decide +kernel
theorem rowBook29 (v : Nat) (hit : b29.rows.find v=some v) : AtFive b29.arcs v := by
  intro V _ _ G _ sz t lo ex
  exact entire ev checked checked20 (fun j hj => by intro U _ _ H _ s q pol; exact extra j hj H s q pol) (show b29.rows.find v=some v from hit) G sz t lo ex
end Sumner.Round58
