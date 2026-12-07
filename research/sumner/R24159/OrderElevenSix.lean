import SixRows00
import SixRows01
import SixRows02
import SixRows03
import SixRows04
import SixRows05
import SixRows06
import SixRows07
import SixRows08
import SixRows09
import SixRows10
import SixRows11
import SixRows12
import SixRows13
import SixRows14
import SixCover
import Glue
open Digraph SumnerUniversalTournamentConjecture Sumner.Eight.Helpers Sumner.Round55
open private revSemi revTour from Glue
namespace Sumner.Round59
def catalogue : Nat → Book
  | 0 => book0
  | 1 => book1
  | 2 => book2
  | 3 => book3
  | 4 => book4
  | 5 => book5
  | 6 => book6
  | 7 => book7
  | 8 => book8
  | 9 => book9
  | 10 => book10
  | 11 => book11
  | 12 => book12
  | 13 => book13
  | 14 => book14
  | _ => default
private theorem readID5 (i : ℕ) (hi : coreID 5 i=true) : (catalogue i).arcs=coreArcs i ∧ covers6 (catalogue i) 5=true := by
  simp [coreID] at hi
  have casesI : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 ∨ i=6 ∨ i=7 ∨ i=8 ∨ i=9 ∨ i=10 ∨ i=11 ∨ i=12 ∨ i=13 ∨ i=14 := by omega
  rcases casesI with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ⟨rfl,cover0⟩
  · exact ⟨rfl,cover1⟩
  · exact ⟨rfl,cover2⟩
  · exact ⟨rfl,cover3⟩
  · exact ⟨rfl,cover4⟩
  · exact ⟨rfl,cover5⟩
  · exact ⟨rfl,cover6⟩
  · exact ⟨rfl,cover7⟩
  · exact ⟨rfl,cover8⟩
  · exact ⟨rfl,cover9⟩
  · exact ⟨rfl,cover10⟩
  · exact ⟨rfl,cover11⟩
  · exact ⟨rfl,cover12⟩
  · exact ⟨rfl,cover13⟩
  · exact ⟨rfl,cover14⟩
theorem catalogSix {W : Type} [Fintype W] [DecidableEq W] (D : Digraph W) [DecidableRel D.Adj]
    (tree : SumnerUniversalTournamentConjecture.IsOrientedTree D) (size : Fintype.card W=11)
    (five : (Sumner.Eight.Helpers.leaves D).card=6) :
    ∃ (i v : ℕ),coreID 5 i=true ∧ (catalogue i).rows.find v=some v ∧ IsRow D 5 (catalogue i) v := by
  obtain ⟨bk,v,⟨i,hi,rfl⟩,mem,iso⟩ := coverOf D tree (k:=4) size five
    (Good:=fun bk => ∃ i,coreID 5 i=true ∧ bk=catalogue i) (by
      intro E h
      obtain ⟨i,hi,p,hp⟩ := cores5 E h
      have info := readID5 i hi
      exact ⟨catalogue i,p,info.1.symm ▸ hp,info.2,i,hi,rfl⟩)
  exact ⟨i,v,hi,mem,iso⟩
theorem dispatch (i v : Nat) (hi : coreID 5 i=true) (hit : (catalogue i).rows.find v=some v) : AtFive (catalogue i).arcs v := by
  intro V _ _ G _ sz t lo ex
  match i with
  | 0 => exact rows0 v hit G sz t lo ex
  | 1 => exact rows1 v hit G sz t lo ex
  | 2 => exact rows2 v hit G sz t lo ex
  | 3 => exact rows3 v hit G sz t lo ex
  | 4 => exact rows4 v hit G sz t lo ex
  | 5 => exact rows5 v hit G sz t lo ex
  | 6 => exact rows6 v hit G sz t lo ex
  | 7 => exact rows7 v hit G sz t lo ex
  | 8 => exact rows8 v hit G sz t lo ex
  | 9 => exact rows9 v hit G sz t lo ex
  | 10 => exact rows10 v hit G sz t lo ex
  | 11 => exact rows11 v hit G sz t lo ex
  | 12 => exact rows12 v hit G sz t lo ex
  | 13 => exact rows13 v hit G sz t lo ex
  | 14 => exact rows14 v hit G sz t lo ex
  | j+15 => simp [coreID] at hi <;> omega
theorem embeds11_six_exact5 {W V : Type} [Fintype W] [DecidableEq W] [Fintype V] [DecidableEq V]
    {D : Digraph W} [DecidableRel D.Adj] {G : Digraph V} [DecidableRel G.Adj]
    (sz : Fintype.card W=11) (tr : IsOrientedTree D) (host : Fintype.card V=20)
    (t : G.IsTournament) (six : (leaves D).card=6) (hs : semi G 5) (ex : ¬semi G 6) : Embeds D G := by
  obtain ⟨i,v,hi,hit,b,e,iso⟩ := catalogSix D tr sz six
  obtain ⟨f,fi⟩ := dispatch i v hi hit (reverseIf b G) host (revTour G t b)
    ((revSemi G b _).mpr hs) (fun h => ex ((revSemi G b _).mp h))
  refine ⟨⟨fun w => f (e w),?_⟩,fi.comp e.injective⟩
  intro x y a
  cases b
  · exact f.map_adj' ((iso x y).mp a)
  · exact f.map_adj' ((iso y x).mp a)

theorem embeds11_six {W V : Type} [Fintype W] [DecidableEq W] [Fintype V] [DecidableEq V]
    {D : Digraph W} [DecidableRel D.Adj] {G : Digraph V} [DecidableRel G.Adj]
    (sz : Fintype.card W=11) (tr : IsOrientedTree D) (host : Fintype.card V=20)
    (t : G.IsTournament) (six : (leaves D).card=6) (hs : semi G 5) : Embeds D G := by
  by_cases h : semi G 6
  · exact Sumner.Round52.embeds_six sz tr host t six (by decide) (by decide) h
  · exact embeds11_six_exact5 sz tr host t six hs h
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem countSix : ((List.range 15).map (fun i => (catalogue i).rows.count)).sum=13640 := by decide +kernel
end Sumner.Round59
