from pathlib import Path
p=Path(__file__).resolve().parent
old=(p.parent/'R24159/SixHost.lean').read_text()
batch=(p.parent/'R24159/SixBatch.lean').read_text()
bands=[[4,15],list(range(10,16)),list(range(4,10)),list(range(6,15)),list(range(5,14))]
for n in [5,6]:
 ns=f'Sumner.Round60.K{n}'
 graph='Sumner.Round55.rowGraph 6' if n==5 else 'Sumner.Round59.sixGraph 5'
 check='Cut.check c 6' if n==5 else 'Sumner.Round59.cut6 c 5'
 s='import Intermediate20\nimport Rows20\nimport SixHost\n'+old[old.index('open Finset'):old.index('open Sumner.Round58')]+'open Sumner.Round57 Sumner.Round60\nopen private highExists from SelectCore\nnamespace '+ns+'\n'
 s+=old[old.index('def AtFive'):old.index('theorem atDegree')].replace('AtFive','AtFour').replace('sixGraph 5',graph).replace('semi G 5 → ¬semi G 6','semi G 4 → ¬semi G 5 → CutConnected G')
 s+='def band : Nat → List Nat\n'+''.join(f'  | {i if i<4 else "_"} => {b}\n' for i,b in enumerate(bands))
 v=old[old.index('def useCuts'):old.index('  by_cases h : Polar G')].replace('cut6 c 5',check).replace(' (pol : 2<m → InPolar E v)','').replace('AtFive','AtFour').replace('lo ex','lo ex conn').replace('5≤degreeS','4≤degreeS').replace(' x≤14',' x≤15').replace('x≠5','x≠4').replace('x≠14','x≠15').replace('6≤degreeS','5≤degreeS').replace('sixGraph 5',graph).replace('apply atDegree','apply Sumner.Round'+('58' if n==5 else '59')+'.atDegree')
 s+=v+'''  rcases m with _|m
  · obtain ⟨x,a,b⟩ := useful G true sz t lo conn
    apply run x; simp only [band,List.mem_cons,List.not_mem_nil,or_false]; omega
  · obtain ⟨x,a,b⟩ := useful G false sz t lo conn
    apply run x; have := total x; simp only [band,List.mem_cons,List.not_mem_nil,or_false]; omega
'''
 s+=old[old.index('structure Verified'):old.index('end Sumner.Round59')].replace('AtFive','AtFour').replace(' (pol : 2<m → InPolar E v)','').replace('lo ex','lo ex conn').replace('useRows ok pol','useRows ok')
 a=batch[batch.index('inductive DataTree'):batch.index('      apply useRows')].replace(' (hard : List Nat)','').replace(' && (decide (m≤2) || hard.contains v)','').replace('check E hard','check E').replace('{E hard}','{E}').replace('    (pol : ∀ v∈hard, InPolar E v)','    ').replace('lo ex','lo ex conn')
 s+=a+'      exact useRows ok.1.1 G sz t lo ex conn\n'+batch[batch.index('    · split at h'):].replace('end Sumner.Round59','end '+ns)
 (p/f'FourHost{n}.lean').write_text(s)
