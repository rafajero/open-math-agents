"""Repair the 3+4, two-majority-pin example recorded in R24140."""
from pathlib import Path
from itertools import combinations
import json

def check(example):
    rows=example['rows']
    core=range(7)
    pins=example['pins']
    assert example['minority']==3 and len(pins)==2 and min(pins)>=3
    def adj(x,y): return bool((rows[x] >> y) & 1)
    edges=[(x,x+1) if adj(x,x+1) else (x+1,x) for x in range(6)]
    edges.extend((x,7+x) if x<3 else (7+x,x) for x in core)
    def candidates(image,x):
        return {y for y in range(26) if y not in image and adj(image[x],y)==(x<3)}
    bad=[]
    for n in range(1,8):
        for group in combinations(core,n):
            union=set.union(*(candidates(list(core),x) for x in group))
            if len(union)<n:bad.append((group,sorted(union)))
    assert len(bad)==1 and len(bad[0][0])==5
    def match(choices,allocated):
        if not choices:return []
        for y in sorted(choices[0]-allocated):
            tail=match(choices[1:],allocated|{y})
            if tail is not None:return [y]+tail
        return None
    for x in range(3):
        for z in range(7,26):
            image=list(core); image[x]=z
            if not all(adj(image[u],image[v]) for u,v in edges[:6]):continue
            leaves=match([candidates(image,q) for q in core],set())
            if leaves is None:continue
            f=image+leaves
            assert len(set(f))==14 and all(adj(f[u],f[v]) for u,v in edges)
            assert all(f[q]==q and len(candidates(image,q))>=7 for q in pins)
            return dict(old_witness=bad,changed_parent=x,new_image=z,preserved=pins,embedding=f)
    raise AssertionError('No repair by changing one minority image')

if __name__=='__main__':
    parent = Path(__file__).resolve().parent.parent
    source = next(parent / name / 'examples.json' for name in ('R24140','r24140')
                  if (parent / name / 'examples.json').is_file())
    data = json.loads(source.read_text())
    ex,=[e for e in data if e['minority']==3 and e['pins']==[5,6]]
    print(json.dumps(check(ex)))
