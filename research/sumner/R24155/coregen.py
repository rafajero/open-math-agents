from generate import p,books,arc,move,mod,json
# Small arc functions avoid importing the large leaf tables in core checks.
s='import CoreCheck\nnamespace Sumner.Round55\n'
s+='def coreArcs : ℕ → Edges\n'+''.join(f'  | {i} => {arc(E)}\n' for i,(m,E) in enumerate(books))+'  | _ => []\n'
s+='def coreID (m i : ℕ) : Bool := if m=5 then decide (i < 15) else decide (15 ≤ i ∧ i < 64)\nend Sumner.Round55\n'
(p/'CoreNames.lean').write_text(s)
mods=[]
for m in (5,6):
    items=json.load((p/f'core{m}.json').open())
    width=96
    for j in range(0,len(items),width):
        name=f'Word{m}B{j//width:02}';mods.append(name)
        data='['+','.join(f'({i},{move(q,r)})' for i,q,r in items[j:j+width])+']'
        (p/(name+'.lean')).write_text(f'''import CoreNames
namespace Sumner.Round55
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def w{m}b{j//width} : List (ℕ × Move) := {data}
theorem v{m}b{j//width} : coreTest {m} coreArcs (coreID {m}) (((coreWords {m-1}).drop {j}).take {width}) w{m}b{j//width}=true := by decide +kernel
end Sumner.Round55
''')
s=''.join('import '+mod+'\n' for mod in mods)+'namespace Sumner.Round55\nset_option maxRecDepth 1000000\nset_option maxHeartbeats 0\n'
for m,count in [(5,4),(6,40)]:
    s+=f'''theorem cores{m} : ∀ E∈coreWords {m-1}, ∃ i, coreID {m} i=true ∧ ∃ p : Move,p.valid {m} E (coreArcs i)=true := by
  apply slices (n:={count}) (w:=96) (by decide) (by decide +kernel)
  intro i
  fin_cases i
'''
    s+=''.join(f'  · exact readCore v{m}b{j}\n' for j in range(count))
(p/'CoreComplete.lean').write_text(s+'end Sumner.Round55\n')
