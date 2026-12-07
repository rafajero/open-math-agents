from pathlib import Path
import re
p=Path(__file__).resolve().parent
s=(p.parent/'R24156/Dispatch6.lean').read_text().split('theorem embeds11',1)[0].replace('import Glue','import Dispatch6').replace('import Table','import ExactBook').replace('namespace Sumner.Round56','open Sumner.Round56\nopen private revTour revSemi from Glue\nnamespace Sumner.Round58').replace('dispatch6','dispatchFive').replace('RowOK 6','AtFive').replace('exact rows','exact rowBook')
s+='''theorem embeds11_exact5 {W V : Type} [Fintype W] [DecidableEq W] [Fintype V] [DecidableEq V]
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
'''
(p/'Conclusion58.lean').write_text(s)
s=(p.parent/'R24157/Frontier57.lean').read_text().split('def Remaining',1)[1].split('theorem outer_H2_iff_remaining',1)[0].replace('if n=10 then 4 else n-5','if n=11 ∧ L.card=5 then 5 else if n=10 then 4 else n-5')
(p/'Frontier58.lean').write_text('''import Frontier57
import Conclusion58
open Finset Digraph SumnerUniversalTournamentConjecture Sumner.Eight.Helpers Sumner.Repeated
namespace Sumner.Round58
def Remaining'''+s+'''theorem outer_H2_iff_remaining :
    OMA.R_SumnerUniversalTournamentConjecture_sumner_conjecture_R1_H3_R1_H3_R1_H2_R1.H2 ↔ Remaining := by
  refine ⟨?_,?_⟩
  · intro h n hn W _ _ D _ sz tr nh L hk cap hc V _ _ G _ host t conn irr B hb outside _
    exact h n hn D sz tr nh hk cap hc G host t conn irr hb outside
  · intro h
    apply Sumner.Round57.outer_H2_iff_remaining.mpr
    intro n hn W _ _ D _ sz tr nh L hk cap hc V _ _ G _ host t conn irr B hb outside low
    by_cases e : n=11 ∧ L.card=5
    · by_cases hs : semi G 5
      · exact embeds11_five (sz.trans e.1) tr (by simpa [e.1] using host) t e.2 hs
      · exact h n hn D sz tr nh hk cap hc G host t conn irr hb outside (by change ¬semi G (if n=11 ∧ L.card=5 then 5 else if n=10 then 4 else n-5); rw [if_pos e]; exact hs)
    · exact h n hn D sz tr nh hk cap hc G host t conn irr hb outside (by change ¬semi G (if n=11 ∧ L.card=5 then 5 else if n=10 then 4 else n-5); rw [if_neg e]; exact low)
end Sumner.Round58
''')
names='five_arcs bridge pool extend atDegree extraCut finish original row20 entire dispatchFive embeds11_exact5 embeds11_five outer_H2_iff_remaining'.split()+['rowBook'+str(i) for i in range(15,64)]
audit='import Frontier58\nopen Sumner.Round58\n'+''.join('#print axioms Sumner.Round58.'+n+'\n' for n in names)
for i in range(15,64):
 f=f'ExactBook{i:02}';names=re.findall(r'^private theorem (r\d+) ',(p/(f+'.lean')).read_text(),re.M)
 if names:audit+='section\nopen private '+' '.join(names)+' from '+f+'\n'+''.join('#print axioms '+n+'\n' for n in names)+'end\n'
(p/'Audit58.lean').write_text(audit)
