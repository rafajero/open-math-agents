import Dispatch5
import BandBook00
import BandBook01
import BandBook02
import BandBook03
import BandBook04
import BandBook05
import BandBook06
import BandBook07
import BandBook08
import BandBook09
import BandBook10
import BandBook11
import BandBook12
import BandBook13
import BandBook14
open Digraph SumnerUniversalTournamentConjecture Sumner.Round55 Sumner.Eight.Helpers Sumner.Repeated
open Sumner.Round56
open private revTour revSemi from Glue
namespace Sumner.Round57
theorem dispatch4 (i v : Nat) (hi : coreID 5 i=true) (hit : (book i).rows.find v=some v) : exactRow (book i).arcs v := by
  intro V _ _ G _ sz t lo ex mix
  match i with
  | 0 => exact band0 v hit G sz t lo ex mix
  | 1 => exact band1 v hit G sz t lo ex mix
  | 2 => exact band2 v hit G sz t lo ex mix
  | 3 => exact band3 v hit G sz t lo ex mix
  | 4 => exact band4 v hit G sz t lo ex mix
  | 5 => exact band5 v hit G sz t lo ex mix
  | 6 => exact band6 v hit G sz t lo ex mix
  | 7 => exact band7 v hit G sz t lo ex mix
  | 8 => exact band8 v hit G sz t lo ex mix
  | 9 => exact band9 v hit G sz t lo ex mix
  | 10 => exact band10 v hit G sz t lo ex mix
  | 11 => exact band11 v hit G sz t lo ex mix
  | 12 => exact band12 v hit G sz t lo ex mix
  | 13 => exact band13 v hit G sz t lo ex mix
  | 14 => exact band14 v hit G sz t lo ex mix
  | z+15 => simp [coreID] at hi
theorem total140 : count0+count1+count2+count3+count4+count5+count6+count7+count8+count9+count10+count11+count12+count13+count14=140 := by rw [tally0,tally1,tally2,tally3,tally4,tally5,tally6,tally7,tally8,tally9,tally10,tally11,tally12,tally13,tally14]
theorem embeds10_exact4 {W V : Type} [Fintype W] [DecidableEq W] [Fintype V] [DecidableEq V]
    {D : Digraph W} [DecidableRel D.Adj] {G : Digraph V} [DecidableRel G.Adj]
    (sz : Fintype.card W=10) (tr : IsOrientedTree D) (host : Fintype.card V=18)
    (t : G.IsTournament) (five : (leaves D).card=5) (hs : semi G 4) (ex : ¬semi G 5)
    (conn : CutConnected G) : Embeds D G := by
  have mix := mixed_of_cut G host t conn
  apply embeds_of_rows D G tr sz (by decide) five
  intro i v hi hit b
  exact dispatch4 i v hi hit (reverseIf b G) host (revTour G t b)
    ((revSemi G b _).mpr hs) (fun h => ex ((revSemi G b _).mp h)) (mixed_reverse G host t mix b)

theorem embeds10_H2_four {W V : Type} [Fintype W] [DecidableEq W] [Fintype V] [DecidableEq V]
    {D : Digraph W} [DecidableRel D.Adj] {G : Digraph V} [DecidableRel G.Adj]
    (sz : Fintype.card W=10) (tr : IsOrientedTree D) (host : Fintype.card V=18)
    (t : G.IsTournament) (five : (leaves D).card=5) (hs : semi G 4)
    (conn : H2Connected G) : Embeds D G := by
  by_cases h : semi G 5
  · exact embeds10 sz tr host t five h
  · exact embeds10_exact4 sz tr host t five hs h (cut_of_H2 G conn)
end Sumner.Round57
