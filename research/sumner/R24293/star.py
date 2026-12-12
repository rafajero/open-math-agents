"""Check the remaining sample with R24284, assuming exactly one private
sink per center and a strongly connected host as in R4.H2."""
import json
from pathlib import Path
base=Path(__file__).parent
samples={x['key']:x for x in map(json.loads,open(base/'sample.jsonl'))}
def room(A):
    return max([0]+[sum(y for y in A if y>=x)+max(0,x-2) for x in A])
for d in map(json.loads,open(base/'core.jsonl')):
    if d['result']!='residual':continue
    r=samples[d['key']]
    assert all(x==0 for x in r['par'])
    incoming=[];outgoing=[1]
    for code in r['code']:
        (outgoing if code%2 else incoming).append(2 if code<2 else 4)
    i=room(incoming);o=room(outgoing);n=1+sum(incoming+outgoing)
    assert i>0 and o>0 and i+o<=n
    print(json.dumps(dict(key=r['key'],n=n,i=i,o=o,result='strong_host_one_sink')))
