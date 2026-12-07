import OrderElevenResidual
import Four5Book15
import Four5Book16
import Four5Book17
import Four5Book18
import Four5Book19
import Four5Book20
import Four5Book21
import Four5Book22
import Four5Book23
import Four5Book24
import Four5Book25
import Four5Book26
import Four5Book27
import Four5Book28
import Four5Book29
import Four5Book30
import Four5Book31
import Four5Book32
import Four5Book33
import Four5Book34
import Four5Book35
import Four5Book36
import Four5Book37
import Four5Book38
import Four5Book39
import Four5Book40
import Four5Book41
import Four5Book42
import Four5Book43
import Four5Book44
import Four5Book45
import Four5Book46
import Four5Book47
import Four5Book48
import Four5Book49
import Four5Book50
import Four5Book51
import Four5Book52
import Four5Book53
import Four5Book54
import Four5Book55
import Four5Book56
import Four5Book57
import Four5Book58
import Four5Book59
import Four5Book60
import Four5Book61
import Four5Book62
import Four5Book63
import Four6Book00
import Four6Book01
import Four6Book02
import Four6Book03
import Four6Book04
import Four6Book05
import Four6Book06
import Four6Book07
import Four6Book08
import Four6Book09
import Four6Book10
import Four6Book11
import Four6Book12
import Four6Book13
import Four6Book14
open Digraph Finset SumnerUniversalTournamentConjecture Sumner.Round55 Sumner.Eight.Helpers Sumner.Round57
open private revTour revSemi from Glue
namespace Sumner.Round60
theorem revCut {V : Type} [Fintype V] [DecidableEq V] (G : Digraph V) [DecidableRel G.Adj]
    (h : CutConnected G) (b : Bool) : CutConnected (reverseIf b G) := by
  cases b
  · exact h
  · intro A ne prop
    have non : Aᶜ.Nonempty := by by_contra! h; apply prop; simpa using h
    obtain ⟨u,hu,v,hv,e⟩ := h Aᶜ non (by
      intro eq; obtain ⟨w,hw⟩ := ne
      exact (mem_compl.mp (eq ▸ mem_univ w : w∈Aᶜ)) hw)
    exact ⟨v,by simpa using hv,u,mem_compl.mp hu,e⟩
theorem dispatchFive (i v : Nat) (hi : coreID 6 i=true) (hit : (book i).rows.find v=some v) : K5.AtFour (book i).arcs v := by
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
  | 15 => exact rows5_15 v hit G sz t lo ex conn
  | 16 => exact rows5_16 v hit G sz t lo ex conn
  | 17 => exact rows5_17 v hit G sz t lo ex conn
  | 18 => exact rows5_18 v hit G sz t lo ex conn
  | 19 => exact rows5_19 v hit G sz t lo ex conn
  | 20 => exact rows5_20 v hit G sz t lo ex conn
  | 21 => exact rows5_21 v hit G sz t lo ex conn
  | 22 => exact rows5_22 v hit G sz t lo ex conn
  | 23 => exact rows5_23 v hit G sz t lo ex conn
  | 24 => exact rows5_24 v hit G sz t lo ex conn
  | 25 => exact rows5_25 v hit G sz t lo ex conn
  | 26 => exact rows5_26 v hit G sz t lo ex conn
  | 27 => exact rows5_27 v hit G sz t lo ex conn
  | 28 => exact rows5_28 v hit G sz t lo ex conn
  | 29 => exact rows5_29 v hit G sz t lo ex conn
  | 30 => exact rows5_30 v hit G sz t lo ex conn
  | 31 => exact rows5_31 v hit G sz t lo ex conn
  | 32 => exact rows5_32 v hit G sz t lo ex conn
  | 33 => exact rows5_33 v hit G sz t lo ex conn
  | 34 => exact rows5_34 v hit G sz t lo ex conn
  | 35 => exact rows5_35 v hit G sz t lo ex conn
  | 36 => exact rows5_36 v hit G sz t lo ex conn
  | 37 => exact rows5_37 v hit G sz t lo ex conn
  | 38 => exact rows5_38 v hit G sz t lo ex conn
  | 39 => exact rows5_39 v hit G sz t lo ex conn
  | 40 => exact rows5_40 v hit G sz t lo ex conn
  | 41 => exact rows5_41 v hit G sz t lo ex conn
  | 42 => exact rows5_42 v hit G sz t lo ex conn
  | 43 => exact rows5_43 v hit G sz t lo ex conn
  | 44 => exact rows5_44 v hit G sz t lo ex conn
  | 45 => exact rows5_45 v hit G sz t lo ex conn
  | 46 => exact rows5_46 v hit G sz t lo ex conn
  | 47 => exact rows5_47 v hit G sz t lo ex conn
  | 48 => exact rows5_48 v hit G sz t lo ex conn
  | 49 => exact rows5_49 v hit G sz t lo ex conn
  | 50 => exact rows5_50 v hit G sz t lo ex conn
  | 51 => exact rows5_51 v hit G sz t lo ex conn
  | 52 => exact rows5_52 v hit G sz t lo ex conn
  | 53 => exact rows5_53 v hit G sz t lo ex conn
  | 54 => exact rows5_54 v hit G sz t lo ex conn
  | 55 => exact rows5_55 v hit G sz t lo ex conn
  | 56 => exact rows5_56 v hit G sz t lo ex conn
  | 57 => exact rows5_57 v hit G sz t lo ex conn
  | 58 => exact rows5_58 v hit G sz t lo ex conn
  | 59 => exact rows5_59 v hit G sz t lo ex conn
  | 60 => exact rows5_60 v hit G sz t lo ex conn
  | 61 => exact rows5_61 v hit G sz t lo ex conn
  | 62 => exact rows5_62 v hit G sz t lo ex conn
  | 63 => exact rows5_63 v hit G sz t lo ex conn
  | z+64 => simp [coreID] at hi
theorem dispatchSix (i v : Nat) (hi : coreID 5 i=true) (hit : (Sumner.Round59.catalogue i).rows.find v=some v) : K6.AtFour (Sumner.Round59.catalogue i).arcs v := by
  intro V _ _ G _ sz t lo ex conn
  match i with
  | 0 => exact rows6_0 v hit G sz t lo ex conn
  | 1 => exact rows6_1 v hit G sz t lo ex conn
  | 2 => exact rows6_2 v hit G sz t lo ex conn
  | 3 => exact rows6_3 v hit G sz t lo ex conn
  | 4 => exact rows6_4 v hit G sz t lo ex conn
  | 5 => exact rows6_5 v hit G sz t lo ex conn
  | 6 => exact rows6_6 v hit G sz t lo ex conn
  | 7 => exact rows6_7 v hit G sz t lo ex conn
  | 8 => exact rows6_8 v hit G sz t lo ex conn
  | 9 => exact rows6_9 v hit G sz t lo ex conn
  | 10 => exact rows6_10 v hit G sz t lo ex conn
  | 11 => exact rows6_11 v hit G sz t lo ex conn
  | 12 => exact rows6_12 v hit G sz t lo ex conn
  | 13 => exact rows6_13 v hit G sz t lo ex conn
  | 14 => exact rows6_14 v hit G sz t lo ex conn
  | j+15 => simp [coreID] at hi <;> omega
theorem fiveExactFour {W V : Type} [Fintype W] [DecidableEq W] [Fintype V] [DecidableEq V]
    {D : Digraph W} [DecidableRel D.Adj] {G : Digraph V} [DecidableRel G.Adj]
    (sz : Fintype.card W=11) (tr : IsOrientedTree D) (host : Fintype.card V=20)
    (t : G.IsTournament) (five : (leaves D).card=5) (hs : semi G 4) (ex : ¬semi G 5) (conn : CutConnected G) : Embeds D G := by
  apply embeds_of_rows D G tr sz (by decide) five
  intro i v hi hit b
  exact dispatchFive i v hi hit (reverseIf b G) host (revTour G t b)
    ((revSemi G b _).mpr hs) (fun h => ex ((revSemi G b _).mp h)) (revCut G conn b)

theorem sixExactFour {W V : Type} [Fintype W] [DecidableEq W] [Fintype V] [DecidableEq V]
    {D : Digraph W} [DecidableRel D.Adj] {G : Digraph V} [DecidableRel G.Adj]
    (sz : Fintype.card W=11) (tr : IsOrientedTree D) (host : Fintype.card V=20)
    (t : G.IsTournament) (six : (leaves D).card=6) (hs : semi G 4) (ex : ¬semi G 5) (conn : CutConnected G) : Embeds D G := by
  obtain ⟨i,v,hi,hit,b,e,iso⟩ := Sumner.Round59.catalogSix D tr sz six
  obtain ⟨f,fi⟩ := dispatchSix i v hi hit (reverseIf b G) host (revTour G t b)
    ((revSemi G b _).mpr hs) (fun h => ex ((revSemi G b _).mp h)) (revCut G conn b)
  refine ⟨⟨fun w => f (e w),?_⟩,fi.comp e.injective⟩
  intro x y a
  cases b
  · exact f.map_adj' ((iso x y).mp a)
  · exact f.map_adj' ((iso y x).mp a)

theorem embedsFour {W V : Type} [Fintype W] [DecidableEq W] [Fintype V] [DecidableEq V]
    {D : Digraph W} [DecidableRel D.Adj] {G : Digraph V} [DecidableRel G.Adj]
    (sz : Fintype.card W=11) (tr : IsOrientedTree D) (host : Fintype.card V=20)
    (t : G.IsTournament) (lf : (leaves D).card=5 ∨ (leaves D).card=6) (lo : semi G 4) (conn : CutConnected G) : Embeds D G := by
  rcases lf with h|h
  · by_cases hi : semi G 5
    · exact Sumner.Round58.embeds11_five sz tr host t h hi
    · exact fiveExactFour sz tr host t h lo hi conn
  · by_cases hi : semi G 5
    · exact Sumner.Round59.embeds11_six sz tr host t h hi
    · exact sixExactFour sz tr host t h lo hi conn
end Sumner.Round60
