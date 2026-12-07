from pathlib import Path
p=Path(__file__).resolve().parent
s='import OrderElevenResidual\n'+''.join('import '+f.stem+'\n' for f in sorted(p.glob('Four?Book*.lean')))
s+='''open Digraph Finset SumnerUniversalTournamentConjecture Sumner.Round55 Sumner.Eight.Helpers Sumner.Round57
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
'''
five=(p.parent/'R24158/Conclusion58.lean').read_text()
s+=five[five.index('theorem dispatchFive'):five.index('theorem embeds11_exact5')].replace('AtFive','K5.AtFour').replace('rowBook','rows5_').replace('lo ex','lo ex conn')
six=(p.parent/'R24159/OrderElevenSix.lean').read_text()
s+=six[six.index('theorem dispatch ('):six.index('theorem embeds11_six_exact5')].replace('theorem dispatch','theorem dispatchSix').replace('catalogue','Sumner.Round59.catalogue').replace('AtFive','K6.AtFour').replace('exact rows','exact rows6_').replace('lo ex','lo ex conn')
w=five[five.index('theorem embeds11_exact5'):five.index('theorem embeds11_five')].replace('embeds11_exact5','fiveExactFour').replace('hs : semi G 5','hs : semi G 4').replace('ex : ¬semi G 6','ex : ¬semi G 5').replace(' : Embeds D G :=',' (conn : CutConnected G) : Embeds D G :=').replace('((revSemi G b _).mp h))','((revSemi G b _).mp h)) (revCut G conn b)')
s+=w
w=six[six.index('theorem embeds11_six_exact5'):six.index('theorem embeds11_six {')].replace('embeds11_six_exact5','sixExactFour').replace('hs : semi G 5','hs : semi G 4').replace('ex : ¬semi G 6','ex : ¬semi G 5').replace(' : Embeds D G :=',' (conn : CutConnected G) : Embeds D G :=').replace('catalogSix D','Sumner.Round59.catalogSix D').replace(' := dispatch i',' := dispatchSix i').replace('((revSemi G b _).mp h))','((revSemi G b _).mp h)) (revCut G conn b)')
s+=w
s+='''theorem embedsFour {W V : Type} [Fintype W] [DecidableEq W] [Fintype V] [DecidableEq V]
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
'''
(p/'FourConclusion60.lean').write_text(s)
s=(p.parent/'R24159/OrderElevenResidual.lean').read_text()
s='import FourConclusion60\n'+s[s.index('open Finset'):s.index('    apply Sumner.Round58')].replace('Round59','Round60').replace('if n=11 then 5','if n=11 then 4')
s+='''    apply Sumner.Round59.outer_H2_iff_remaining.mpr
    intro n hn W _ _ D _ sz tr nh L hk cap hc V _ _ G _ host t conn irr B hb outside low
    by_cases en : n=11
    · by_cases hs : semi G 4
      · apply embedsFour (sz.trans en) tr (by simpa [en] using host) t _ hs (Sumner.Round57.cut_of_H2 G conn)
        change L.card=5 ∨ L.card=6
        omega
      · apply h n hn D sz tr nh hk cap hc G host t conn irr hb outside
        simpa only [if_pos en] using hs
    · apply h n hn D sz tr nh hk cap hc G host t conn irr hb outside
      simpa [en] using low
end Sumner.Round60
'''
(p/'FourResidual60.lean').write_text(s)
