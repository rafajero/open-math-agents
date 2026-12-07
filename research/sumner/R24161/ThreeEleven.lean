import ThreeResidualTen
import Three11K5Book15
import Three11K5Book16
import Three11K5Book17
import Three11K5Book18
import Three11K5Book19
import Three11K5Book20
import Three11K5Book21
import Three11K5Book22
import Three11K5Book23
import Three11K5Book24
import Three11K5Book25
import Three11K5Book26
import Three11K5Book27
import Three11K5Book28
import Three11K5Book29
import Three11K5Book30
import Three11K5Book31
import Three11K5Book32
import Three11K5Book33
import Three11K5Book34
import Three11K5Book35
import Three11K5Book36
import Three11K5Book37
import Three11K5Book38
import Three11K5Book39
import Three11K5Book40
import Three11K5Book41
import Three11K5Book42
import Three11K5Book43
import Three11K5Book44
import Three11K5Book45
import Three11K5Book46
import Three11K5Book47
import Three11K5Book48
import Three11K5Book49
import Three11K5Book50
import Three11K5Book51
import Three11K5Book52
import Three11K5Book53
import Three11K5Book54
import Three11K5Book55
import Three11K5Book56
import Three11K5Book57
import Three11K5Book58
import Three11K5Book59
import Three11K5Book60
import Three11K5Book61
import Three11K5Book62
import Three11K5Book63
import Three11K6Book00
import Three11K6Book01
import Three11K6Book02
import Three11K6Book03
import Three11K6Book04
import Three11K6Book05
import Three11K6Book06
import Three11K6Book07
import Three11K6Book08
import Three11K6Book09
import Three11K6Book10
import Three11K6Book11
import Three11K6Book12
import Three11K6Book13
import Three11K6Book14
open Digraph Finset SumnerUniversalTournamentConjecture Sumner.Round55 Sumner.Eight.Helpers Sumner.Round57
open private revTour revSemi from Glue
namespace Sumner.Round61
theorem dispatchFive (i v : Nat) (hi : coreID 6 i=true) (hit : (book i).rows.find v=some v) : N11K5.AtThree (book i).arcs v := by
  intro V _ _ G _ sz t lo ex conn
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
  | 15 => exact rows11k5_15 v hit G sz t lo ex conn
  | 16 => exact rows11k5_16 v hit G sz t lo ex conn
  | 17 => exact rows11k5_17 v hit G sz t lo ex conn
  | 18 => exact rows11k5_18 v hit G sz t lo ex conn
  | 19 => exact rows11k5_19 v hit G sz t lo ex conn
  | 20 => exact rows11k5_20 v hit G sz t lo ex conn
  | 21 => exact rows11k5_21 v hit G sz t lo ex conn
  | 22 => exact rows11k5_22 v hit G sz t lo ex conn
  | 23 => exact rows11k5_23 v hit G sz t lo ex conn
  | 24 => exact rows11k5_24 v hit G sz t lo ex conn
  | 25 => exact rows11k5_25 v hit G sz t lo ex conn
  | 26 => exact rows11k5_26 v hit G sz t lo ex conn
  | 27 => exact rows11k5_27 v hit G sz t lo ex conn
  | 28 => exact rows11k5_28 v hit G sz t lo ex conn
  | 29 => exact rows11k5_29 v hit G sz t lo ex conn
  | 30 => exact rows11k5_30 v hit G sz t lo ex conn
  | 31 => exact rows11k5_31 v hit G sz t lo ex conn
  | 32 => exact rows11k5_32 v hit G sz t lo ex conn
  | 33 => exact rows11k5_33 v hit G sz t lo ex conn
  | 34 => exact rows11k5_34 v hit G sz t lo ex conn
  | 35 => exact rows11k5_35 v hit G sz t lo ex conn
  | 36 => exact rows11k5_36 v hit G sz t lo ex conn
  | 37 => exact rows11k5_37 v hit G sz t lo ex conn
  | 38 => exact rows11k5_38 v hit G sz t lo ex conn
  | 39 => exact rows11k5_39 v hit G sz t lo ex conn
  | 40 => exact rows11k5_40 v hit G sz t lo ex conn
  | 41 => exact rows11k5_41 v hit G sz t lo ex conn
  | 42 => exact rows11k5_42 v hit G sz t lo ex conn
  | 43 => exact rows11k5_43 v hit G sz t lo ex conn
  | 44 => exact rows11k5_44 v hit G sz t lo ex conn
  | 45 => exact rows11k5_45 v hit G sz t lo ex conn
  | 46 => exact rows11k5_46 v hit G sz t lo ex conn
  | 47 => exact rows11k5_47 v hit G sz t lo ex conn
  | 48 => exact rows11k5_48 v hit G sz t lo ex conn
  | 49 => exact rows11k5_49 v hit G sz t lo ex conn
  | 50 => exact rows11k5_50 v hit G sz t lo ex conn
  | 51 => exact rows11k5_51 v hit G sz t lo ex conn
  | 52 => exact rows11k5_52 v hit G sz t lo ex conn
  | 53 => exact rows11k5_53 v hit G sz t lo ex conn
  | 54 => exact rows11k5_54 v hit G sz t lo ex conn
  | 55 => exact rows11k5_55 v hit G sz t lo ex conn
  | 56 => exact rows11k5_56 v hit G sz t lo ex conn
  | 57 => exact rows11k5_57 v hit G sz t lo ex conn
  | 58 => exact rows11k5_58 v hit G sz t lo ex conn
  | 59 => exact rows11k5_59 v hit G sz t lo ex conn
  | 60 => exact rows11k5_60 v hit G sz t lo ex conn
  | 61 => exact rows11k5_61 v hit G sz t lo ex conn
  | 62 => exact rows11k5_62 v hit G sz t lo ex conn
  | 63 => exact rows11k5_63 v hit G sz t lo ex conn
  | z+64 => simp [coreID] at hi
theorem dispatchSix (i v : Nat) (hi : coreID 5 i=true) (hit : (Sumner.Round59.catalogue i).rows.find v=some v) : N11K6.AtThree (Sumner.Round59.catalogue i).arcs v := by
  intro V _ _ G _ sz t lo ex conn
  match i with
  | 0 => exact rows11k6_0 v hit G sz t lo ex conn
  | 1 => exact rows11k6_1 v hit G sz t lo ex conn
  | 2 => exact rows11k6_2 v hit G sz t lo ex conn
  | 3 => exact rows11k6_3 v hit G sz t lo ex conn
  | 4 => exact rows11k6_4 v hit G sz t lo ex conn
  | 5 => exact rows11k6_5 v hit G sz t lo ex conn
  | 6 => exact rows11k6_6 v hit G sz t lo ex conn
  | 7 => exact rows11k6_7 v hit G sz t lo ex conn
  | 8 => exact rows11k6_8 v hit G sz t lo ex conn
  | 9 => exact rows11k6_9 v hit G sz t lo ex conn
  | 10 => exact rows11k6_10 v hit G sz t lo ex conn
  | 11 => exact rows11k6_11 v hit G sz t lo ex conn
  | 12 => exact rows11k6_12 v hit G sz t lo ex conn
  | 13 => exact rows11k6_13 v hit G sz t lo ex conn
  | 14 => exact rows11k6_14 v hit G sz t lo ex conn
  | j+15 => simp [coreID] at hi <;> omega
theorem fiveExactThree {W V : Type} [Fintype W] [DecidableEq W] [Fintype V] [DecidableEq V]
    {D : Digraph W} [DecidableRel D.Adj] {G : Digraph V} [DecidableRel G.Adj]
    (sz : Fintype.card W=11) (tr : IsOrientedTree D) (host : Fintype.card V=20)
    (t : G.IsTournament) (five : (leaves D).card=5) (hs : semi G 3) (ex : ¬semi G 4) (conn : CutConnected G) : Embeds D G := by
  apply embeds_of_rows D G tr sz (by decide) five
  intro i v hi hit b
  exact dispatchFive i v hi hit (reverseIf b G) host (revTour G t b)
    ((revSemi G b _).mpr hs) (fun h => ex ((revSemi G b _).mp h)) (Sumner.Round60.revCut G conn b)

theorem sixExactThree {W V : Type} [Fintype W] [DecidableEq W] [Fintype V] [DecidableEq V]
    {D : Digraph W} [DecidableRel D.Adj] {G : Digraph V} [DecidableRel G.Adj]
    (sz : Fintype.card W=11) (tr : IsOrientedTree D) (host : Fintype.card V=20)
    (t : G.IsTournament) (six : (leaves D).card=6) (hs : semi G 3) (ex : ¬semi G 4) (conn : CutConnected G) : Embeds D G := by
  obtain ⟨i,v,hi,hit,b,e,iso⟩ := Sumner.Round59.catalogSix D tr sz six
  obtain ⟨f,fi⟩ := dispatchSix i v hi hit (reverseIf b G) host (revTour G t b)
    ((revSemi G b _).mpr hs) (fun h => ex ((revSemi G b _).mp h)) (Sumner.Round60.revCut G conn b)
  refine ⟨⟨fun w => f (e w),?_⟩,fi.comp e.injective⟩
  intro x y a
  cases b
  · exact f.map_adj' ((iso x y).mp a)
  · exact f.map_adj' ((iso y x).mp a)

theorem elevenThree {W V : Type} [Fintype W] [DecidableEq W] [Fintype V] [DecidableEq V]
    {D : Digraph W} [DecidableRel D.Adj] {G : Digraph V} [DecidableRel G.Adj]
    (sz : Fintype.card W=11) (tr : IsOrientedTree D) (host : Fintype.card V=20)
    (t : G.IsTournament) (lf : (leaves D).card=5 ∨ (leaves D).card=6) (lo : semi G 3) (conn : CutConnected G) : Embeds D G := by
  rcases lf with h|h
  · by_cases hi : semi G 4
    · exact Sumner.Round60.embedsFour sz tr host t (Or.inl h) hi conn
    · exact fiveExactThree sz tr host t h lo hi conn
  · by_cases hi : semi G 4
    · exact Sumner.Round60.embedsFour sz tr host t (Or.inr h) hi conn
    · exact sixExactThree sz tr host t h lo hi conn
end Sumner.Round61
