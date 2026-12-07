from pathlib import Path
p=Path(__file__).resolve().parent
s=''.join(f'import SixRows{i:02}\n' for i in range(15))+'import SixCover\nimport Glue\nopen Digraph SumnerUniversalTournamentConjecture Sumner.Eight.Helpers Sumner.Round55\nopen private revSemi revTour from Glue\nnamespace Sumner.Round59\n'
s+='def catalogue : Nat → Book\n'+''.join(f'  | {i} => book{i}\n' for i in range(15))+'  | _ => default\n'
old=(p.parent/'R24155/FiveCatalogue.lean').read_text()
frag=old[old.index('private theorem readID5'):old.index('private theorem readID6')].replace('(book i).covers 5','covers6 (catalogue i) 5').replace('book i','catalogue i').replace('rfl,ok','rfl,cover').replace('catalog_10','catalogSix').replace('card W=10','card W=11').replace('card=5','card=6')
s+=frag
s+='theorem dispatch (i v : Nat) (hi : coreID 5 i=true) (hit : (catalogue i).rows.find v=some v) : AtFive (catalogue i).arcs v := by\n  intro V _ _ G _ sz t lo ex\n  match i with\n'+''.join(f'  | {i} => exact rows{i} v hit G sz t lo ex\n' for i in range(15))+'  | j+15 => simp [coreID] at hi <;> omega\n'
s+='''theorem embeds11_six_exact5 {W V : Type} [Fintype W] [DecidableEq W] [Fintype V] [DecidableEq V]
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
'''
(p/'OrderElevenSix.lean').write_text(s)
a=(p.parent/'R24158/Frontier58.lean').read_text();a=a[:a.index('    apply Sumner.Round57')].replace('import Frontier57\nimport Conclusion58','import OrderElevenSix\nimport Frontier58').replace('namespace Sumner.Round58','namespace Sumner.Round59').replace('if n=11 ∧ L.card=5','if n=11')
a+='''    apply Sumner.Round58.outer_H2_iff_remaining.mpr
    intro n hn W _ _ D _ sz tr nh L hk cap hc V _ _ G _ host t conn irr B hb outside low
    by_cases en : n=11
    · by_cases hs : semi G 5
      · have lf : L.card=5 ∨ L.card=6 := by omega
        rcases lf with five|six
        · exact Sumner.Round58.embeds11_five (sz.trans en) tr (by simpa [en] using host) t five hs
        · exact embeds11_six (sz.trans en) tr (by simpa [en] using host) t six hs
      · apply h n hn D sz tr nh hk cap hc G host t conn irr hb outside
        simpa only [if_pos en] using hs
    · apply h n hn D sz tr nh hk cap hc G host t conn irr hb outside
      change ¬semi G (if n=11 ∧ L.card=5 then 5 else if n=10 then 4 else n-5) at low
      simpa [en] using low
end Sumner.Round59
'''
(p/'OrderElevenResidual.lean').write_text(a)
