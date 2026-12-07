"""Import the saved R24154 lists exactly. Emit Lean data and kernel checks."""
from collections import defaultdict
from pathlib import Path
from itertools import permutations,product
import json
p=Path(__file__).resolve().parent
books=defaultdict(list)
for n,edges,keys,_ in map(json.loads,(p.parent/'R24154/pivots.jsonl').open()):
    books[n-5,tuple(map(tuple,edges))].append(keys)
def nums(xs):return '['+','.join(map(str,xs))+']'
def tree(keys):
    if not keys:return '.nil'
    j=len(keys)//2
    return f'(.node {keys[j]} {tree(keys[:j])} {tree(keys[j+1:])})'
def arc(E):return '['+','.join('(%d,%d)'%e for e in E)+']'
def code(t):
    a=0
    for v in t:a=16*a+v
    return a
def move(q,b):return '⟨'+nums(q)+','+('true' if b else 'false')+'⟩'
def mod(i):return f'Book{i:02}'
trans={}
for i,((m,E),keys) in enumerate(books.items()):
    aut=[];name=mod(i)
    for q in permutations(range(m)):
        for flip in (False,True):
            mapped=tuple(sorted((q[b],q[a]) if flip else (q[a],q[b]) for a,b in E))
            if mapped==E:aut.append(move(q,flip))
            inv=tuple(q.index(j) for j in range(m))
            trans.setdefault((m,mapped),(i,inv,flip))
    rows=sorted(code(k) for k in keys)
    assert len(set(rows))==len(rows)
    s=f'''import Orbit
namespace Sumner.Round55
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
def b{i} : Book := ⟨{arc(E)},[{','.join(aut)}],{tree(rows)}⟩
theorem ok{i} : b{i}.covers {m}=true := by decide +kernel
end Sumner.Round55
'''
    if i in [15, 23, 27, 31, 35, 41, 42, 45, 47, 50, 51, 54, 55, 56, 57, 60]:
        s=s[:s.index(f'theorem ok{i}')].replace('import Orbit','import Sections')
        for j in range(2*m):
            s+=f'private theorem head{j} : headOK b{i} {m} {j}=true := by decide +kernel\n'
        s+=f'theorem ok{i} : b{i}.covers {m}=true := by\n  apply ofHeads (by decide +kernel)\n  intro j\n  fin_cases j\n'
        s+=''.join(f'  · exact head{j}\n' for j in range(2*m))+'end Sumner.Round55\n'
    (p/(name+'.lean')).write_text(s)
def words(k):
    if k==0:yield ();return
    for E in words(k-1):
        for tag in range(2*k):
            a,b=tag//2,k
            if tag%2:a,b=b,a
            yield ((a,b),)+E
for m in (5,6):
    data=[trans[m,tuple(sorted(E))] for E in words(m-1)]
    (p/f'core{m}.json').write_text(json.dumps(data,separators=(',',':')))
