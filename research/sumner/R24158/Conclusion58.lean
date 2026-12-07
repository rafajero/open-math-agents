import Dispatch6
import ExactBook15
import ExactBook16
import ExactBook17
import ExactBook18
import ExactBook19
import ExactBook20
import ExactBook21
import ExactBook22
import ExactBook23
import ExactBook24
import ExactBook25
import ExactBook26
import ExactBook27
import ExactBook28
import ExactBook29
import ExactBook30
import ExactBook31
import ExactBook32
import ExactBook33
import ExactBook34
import ExactBook35
import ExactBook36
import ExactBook37
import ExactBook38
import ExactBook39
import ExactBook40
import ExactBook41
import ExactBook42
import ExactBook43
import ExactBook44
import ExactBook45
import ExactBook46
import ExactBook47
import ExactBook48
import ExactBook49
import ExactBook50
import ExactBook51
import ExactBook52
import ExactBook53
import ExactBook54
import ExactBook55
import ExactBook56
import ExactBook57
import ExactBook58
import ExactBook59
import ExactBook60
import ExactBook61
import ExactBook62
import ExactBook63
open Digraph SumnerUniversalTournamentConjecture Sumner.Round55 Sumner.Eight.Helpers Sumner.Repeated
open Sumner.Round56
open private revTour revSemi from Glue
namespace Sumner.Round58
theorem dispatchFive (i v : Nat) (hi : coreID 6 i=true) (hit : (book i).rows.find v=some v) : AtFive (book i).arcs v := by
  intro V _ _ G _ sz t lo ex
  match i with
  | 0 => simp [coreID] at hi
  | 1 => simp [coreID] at hi
  | 2 => simp [coreID] at hi
  | 3 => simp [coreID] at hi
  | 4 => simp [coreID] at hi
  | 5 => simp [coreID] at hi
  | 6 => simp [coreID] at hi
  | 7 => simp [coreID] at hi
  | 8 => simp [coreID] at hi
  | 9 => simp [coreID] at hi
  | 10 => simp [coreID] at hi
  | 11 => simp [coreID] at hi
  | 12 => simp [coreID] at hi
  | 13 => simp [coreID] at hi
  | 14 => simp [coreID] at hi
  | 15 => exact rowBook15 v hit G sz t lo ex
  | 16 => exact rowBook16 v hit G sz t lo ex
  | 17 => exact rowBook17 v hit G sz t lo ex
  | 18 => exact rowBook18 v hit G sz t lo ex
  | 19 => exact rowBook19 v hit G sz t lo ex
  | 20 => exact rowBook20 v hit G sz t lo ex
  | 21 => exact rowBook21 v hit G sz t lo ex
  | 22 => exact rowBook22 v hit G sz t lo ex
  | 23 => exact rowBook23 v hit G sz t lo ex
  | 24 => exact rowBook24 v hit G sz t lo ex
  | 25 => exact rowBook25 v hit G sz t lo ex
  | 26 => exact rowBook26 v hit G sz t lo ex
  | 27 => exact rowBook27 v hit G sz t lo ex
  | 28 => exact rowBook28 v hit G sz t lo ex
  | 29 => exact rowBook29 v hit G sz t lo ex
  | 30 => exact rowBook30 v hit G sz t lo ex
  | 31 => exact rowBook31 v hit G sz t lo ex
  | 32 => exact rowBook32 v hit G sz t lo ex
  | 33 => exact rowBook33 v hit G sz t lo ex
  | 34 => exact rowBook34 v hit G sz t lo ex
  | 35 => exact rowBook35 v hit G sz t lo ex
  | 36 => exact rowBook36 v hit G sz t lo ex
  | 37 => exact rowBook37 v hit G sz t lo ex
  | 38 => exact rowBook38 v hit G sz t lo ex
  | 39 => exact rowBook39 v hit G sz t lo ex
  | 40 => exact rowBook40 v hit G sz t lo ex
  | 41 => exact rowBook41 v hit G sz t lo ex
  | 42 => exact rowBook42 v hit G sz t lo ex
  | 43 => exact rowBook43 v hit G sz t lo ex
  | 44 => exact rowBook44 v hit G sz t lo ex
  | 45 => exact rowBook45 v hit G sz t lo ex
  | 46 => exact rowBook46 v hit G sz t lo ex
  | 47 => exact rowBook47 v hit G sz t lo ex
  | 48 => exact rowBook48 v hit G sz t lo ex
  | 49 => exact rowBook49 v hit G sz t lo ex
  | 50 => exact rowBook50 v hit G sz t lo ex
  | 51 => exact rowBook51 v hit G sz t lo ex
  | 52 => exact rowBook52 v hit G sz t lo ex
  | 53 => exact rowBook53 v hit G sz t lo ex
  | 54 => exact rowBook54 v hit G sz t lo ex
  | 55 => exact rowBook55 v hit G sz t lo ex
  | 56 => exact rowBook56 v hit G sz t lo ex
  | 57 => exact rowBook57 v hit G sz t lo ex
  | 58 => exact rowBook58 v hit G sz t lo ex
  | 59 => exact rowBook59 v hit G sz t lo ex
  | 60 => exact rowBook60 v hit G sz t lo ex
  | 61 => exact rowBook61 v hit G sz t lo ex
  | 62 => exact rowBook62 v hit G sz t lo ex
  | 63 => exact rowBook63 v hit G sz t lo ex
  | z+64 => simp [coreID] at hi
theorem embeds11_exact5 {W V : Type} [Fintype W] [DecidableEq W] [Fintype V] [DecidableEq V]
    {D : Digraph W} [DecidableRel D.Adj] {G : Digraph V} [DecidableRel G.Adj]
    (sz : Fintype.card W=11) (tr : IsOrientedTree D) (host : Fintype.card V=20)
    (t : G.IsTournament) (five : (leaves D).card=5) (hs : semi G 5) (ex : ¬semi G 6) : Embeds D G := by
  apply embeds_of_rows D G tr sz (by decide) five
  intro i v hi hit b
  exact dispatchFive i v hi hit (reverseIf b G) host (revTour G t b)
    ((revSemi G b _).mpr hs) (fun h => ex ((revSemi G b _).mp h))

theorem embeds11_five {W V : Type} [Fintype W] [DecidableEq W] [Fintype V] [DecidableEq V]
    {D : Digraph W} [DecidableRel D.Adj] {G : Digraph V} [DecidableRel G.Adj]
    (sz : Fintype.card W=11) (tr : IsOrientedTree D) (host : Fintype.card V=20)
    (t : G.IsTournament) (five : (leaves D).card=5) (hs : semi G 5) : Embeds D G := by
  by_cases h : semi G 6
  · exact embeds11 sz tr host t five h
  · exact embeds11_exact5 sz tr host t five hs h
end Sumner.Round58
