"""Compare the kernel-checked data literals with the original R24154 row archive."""
from ast import literal_eval
from collections import Counter
import gzip,json,re
from pathlib import Path
p=Path(__file__).resolve().parent
actual=Counter()
for i in range(64):
    s=(p/f'Book{i:02}.lean').read_text()
    data=next(line for line in s.splitlines() if line.startswith(f'def b{i} : Book'))
    m=5 if i<15 else 6
    arcs=tuple(literal_eval(data.split('⟨',1)[1].split('],')[0]+']'))
    for code in re.findall(r'\(\.node (\d+)',data):
        raw=int(code)
        tags=tuple((raw>>(4*j))%16 for j in (4,3,2,1,0))
        assert list(tags)==sorted(tags) and max(tags)<2*m and raw<16**5
        actual[m+5,arcs,tags]+=1
expected=Counter()
with gzip.open(p.parent/'R24154/pivots.jsonl.gz','rt') as f:
    for n,E,tags,_ in map(json.loads,f):
        expected[n,tuple(map(tuple,E)),tuple(tags)]+=1
assert actual==expected and len(actual)==23057 and all(v==1 for v in actual.values())
print('Exact row-by-row correspondence with R24154:',len(actual),'rows; 4257 at n=10 and 18800 at n=11.')
