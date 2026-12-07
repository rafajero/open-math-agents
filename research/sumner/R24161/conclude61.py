from pathlib import Path
import re
p=Path(__file__).resolve().parent;r=p.parent/'R24160'
def imports(n): return ''.join('import '+f.stem+'\n' for f in sorted(p.glob(f'Three{n}K?Book*.lean')))
src=(p.parent/'R24157/Conclusion57.lean').read_text()
s='import FourResidual60\n'+imports(10)+src[src.index('open Digraph'):src.index('theorem total140')].replace('namespace Sumner.Round57','open Sumner.Round57\nnamespace Sumner.Round61').replace('dispatch4','dispatch10').replace('exactRow','N10K5.AtThree').replace('ex mix','ex conn');s=re.sub(r'exact band(\d+)',r'exact rows10k5_\1',s)
s+=src[src.index('theorem embeds10_exact4'):src.index('theorem embeds10_H2_four')].replace('embeds10_exact4','tenExactThree').replace('semi G 4','semi G 3').replace('semi G 5','semi G 4').replace('  have mix := mixed_of_cut G host t conn\n','').replace('dispatch4','dispatch10').replace('mixed_reverse G host t mix b','Sumner.Round60.revCut G conn b')
s+=src[src.index('theorem embeds10_H2_four'):].replace('embeds10_H2_four','tenH2Three').replace('hs : semi G 4','hs : semi G 3').replace('by_cases h : semi G 5','by_cases h : semi G 4').replace('exact embeds10 sz tr host t five h','exact Sumner.Round57.embeds10_H2_four sz tr host t five h conn').replace('exact embeds10_exact4','exact tenExactThree').replace('end Sumner.Round57','end Sumner.Round61')
(p/'ThreeTen.lean').write_text(s)
s=(r/'FourResidual60.lean').read_text().replace('import FourConclusion60','import ThreeTen').replace('namespace Sumner.Round60','namespace Sumner.Round61').replace('end Sumner.Round60','end Sumner.Round61').replace('if n=10 then 4','if n=10 then 3').replace('Sumner.Round59.outer','Sumner.Round60.outer').replace('by_cases en : n=11','by_cases en : n=10').replace('by_cases hs : semi G 4','by_cases hs : semi G 3').replace('apply embedsFour','apply tenH2Three').replace('hs (Sumner.Round57.cut_of_H2 G conn)','hs conn').replace('change L.card=5 ∨ L.card=6','change L.card=5').replace('simpa only [if_pos en] using hs','simpa [en] using hs')
(p/'ThreeResidualTen.lean').write_text(s)
if list(p.glob('Three11K?Book*.lean')):
 s=(r/'FourConclusion60.lean').read_text()
 s='import ThreeResidualTen\n'+imports(11)+s[s.index('open Digraph'):s.index('theorem revCut')]+s[s.index('theorem dispatchFive'):]
 s=s.replace('Round60','Round61').replace('K5.AtFour','N11K5.AtThree').replace('K6.AtFour','N11K6.AtThree').replace('rows5_','rows11k5_').replace('rows6_','rows11k6_').replace('ExactFour','ExactThree').replace('revCut G','Sumner.Round60.revCut G').replace('semi G 4','semi G 3').replace('semi G 5','semi G 4').replace('embedsFour {','elevenThree {')
 s=s.replace('Sumner.Round58.embeds11_five sz tr host t h hi','Sumner.Round60.embedsFour sz tr host t (Or.inl h) hi conn').replace('Sumner.Round59.embeds11_six sz tr host t h hi','Sumner.Round60.embedsFour sz tr host t (Or.inr h) hi conn')
 (p/'ThreeEleven.lean').write_text(s)
 s=(r/'FourResidual60.lean').read_text().replace('import FourConclusion60','import ThreeEleven').replace('namespace Sumner.Round60','namespace Sumner.Round61.Final').replace('end Sumner.Round60','end Sumner.Round61.Final').replace('then 4','then 3').replace('Sumner.Round59.outer','Sumner.Round61.outer').replace('hs : semi G 4','hs : semi G 3').replace('apply embedsFour','apply Sumner.Round61.elevenThree')
 (p/'ThreeResidualBoth.lean').write_text(s)
if list(p.glob('Three11K?Book*.lean')):
 s=s.replace('import ThreeEleven','import ThreeEleven\nimport ThreeFloor').replace('        (¬ Sumner.Eight.Helpers.semi','        Sumner.Eight.Helpers.semi G 2 →\n        (¬ Sumner.Eight.Helpers.semi').replace('hb outside _\n','hb outside _ _\n').replace('    by_cases en : n=11','    have floor := Sumner.Round61.semiTwoOfH2 G (by omega) conn\n    by_cases en : n=11').replace('hb outside\n        simpa','hb outside floor\n        simpa').replace('hb outside\n      simpa','hb outside floor\n      simpa')
 (p/'ThreeResidualBoth.lean').write_text(s)
