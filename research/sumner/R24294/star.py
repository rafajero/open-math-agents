"""Recheck the 380 R24293 residual stars against the multiplicity-free bound."""
from pathlib import Path
import json
src=Path(__file__).resolve().parent.parent/'R24293'
samples={x['key']:x for x in map(json.loads,open(src/'sample.jsonl'))}
count=0
for row in map(json.loads,open(src/'core.jsonl')):
    if row['result']!='residual':continue
    key=row['key']
    r=samples[key]
    assert all(x==0 for x in r['par'])
    c=r['code']
    d,e=c.count(0),c.count(1)
    p=sum(t>1 and t%2==0 for t in c)
    q=sum(t>1 and t%2==1 for t in c)
    assert d+e+p+q+1==r['h'] and d>=p+1 and d+p>=2*q
    print(json.dumps(dict(key=key,d=d,e=e,p=p,q=q,result='all_multiplicities')))
    count+=1
assert count==380
