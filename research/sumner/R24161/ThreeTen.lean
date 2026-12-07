import FourResidual60
import Three10K5Book00
import Three10K5Book01
import Three10K5Book02
import Three10K5Book03
import Three10K5Book04
import Three10K5Book05
import Three10K5Book06
import Three10K5Book07
import Three10K5Book08
import Three10K5Book09
import Three10K5Book10
import Three10K5Book11
import Three10K5Book12
import Three10K5Book13
import Three10K5Book14
open Digraph SumnerUniversalTournamentConjecture Sumner.Round55 Sumner.Eight.Helpers Sumner.Repeated
open Sumner.Round56
open private revTour revSemi from Glue
open Sumner.Round57
namespace Sumner.Round61
theorem dispatch10 (i v : Nat) (hi : coreID 5 i=true) (hit : (book i).rows.find v=some v) : N10K5.AtThree (book i).arcs v := by
  intro V _ _ G _ sz t lo ex conn
  match i with
  | 0 => exact rows10k5_0 v hit G sz t lo ex conn
  | 1 => exact rows10k5_1 v hit G sz t lo ex conn
  | 2 => exact rows10k5_2 v hit G sz t lo ex conn
  | 3 => exact rows10k5_3 v hit G sz t lo ex conn
  | 4 => exact rows10k5_4 v hit G sz t lo ex conn
  | 5 => exact rows10k5_5 v hit G sz t lo ex conn
  | 6 => exact rows10k5_6 v hit G sz t lo ex conn
  | 7 => exact rows10k5_7 v hit G sz t lo ex conn
  | 8 => exact rows10k5_8 v hit G sz t lo ex conn
  | 9 => exact rows10k5_9 v hit G sz t lo ex conn
  | 10 => exact rows10k5_10 v hit G sz t lo ex conn
  | 11 => exact rows10k5_11 v hit G sz t lo ex conn
  | 12 => exact rows10k5_12 v hit G sz t lo ex conn
  | 13 => exact rows10k5_13 v hit G sz t lo ex conn
  | 14 => exact rows10k5_14 v hit G sz t lo ex conn
  | z+15 => simp [coreID] at hi
theorem tenExactThree {W V : Type} [Fintype W] [DecidableEq W] [Fintype V] [DecidableEq V]
    {D : Digraph W} [DecidableRel D.Adj] {G : Digraph V} [DecidableRel G.Adj]
    (sz : Fintype.card W=10) (tr : IsOrientedTree D) (host : Fintype.card V=18)
    (t : G.IsTournament) (five : (leaves D).card=5) (hs : semi G 3) (ex : ¬semi G 4)
    (conn : CutConnected G) : Embeds D G := by
  apply embeds_of_rows D G tr sz (by decide) five
  intro i v hi hit b
  exact dispatch10 i v hi hit (reverseIf b G) host (revTour G t b)
    ((revSemi G b _).mpr hs) (fun h => ex ((revSemi G b _).mp h)) (Sumner.Round60.revCut G conn b)

theorem tenH2Three {W V : Type} [Fintype W] [DecidableEq W] [Fintype V] [DecidableEq V]
    {D : Digraph W} [DecidableRel D.Adj] {G : Digraph V} [DecidableRel G.Adj]
    (sz : Fintype.card W=10) (tr : IsOrientedTree D) (host : Fintype.card V=18)
    (t : G.IsTournament) (five : (leaves D).card=5) (hs : semi G 3)
    (conn : H2Connected G) : Embeds D G := by
  by_cases h : semi G 4
  · exact Sumner.Round57.embeds10_H2_four sz tr host t five h conn
  · exact tenExactThree sz tr host t five hs h (cut_of_H2 G conn)
end Sumner.Round61
