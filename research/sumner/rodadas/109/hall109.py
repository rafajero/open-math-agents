"""Check two distinct parent sites against every internal quartet of Paley7."""
from pathlib import Path
from collections import Counter
from itertools import combinations
import sys
P=[22,44,88,49,98,69,11]
def permits(g,z):
    singleton=set()
    for i,s in enumerate((*P,*g)):
        if i<7 and z>>i&1:continue
        a=s&z
        if not a:return False
        if a.bit_count()==1:
            if a in singleton:return False
            singleton.add(a)
    return True
def independent(g,z):
    rows=[s&z for i,s in enumerate((*P,*g)) if i>=7 or not(z>>i&1)]
    return all(x and y and (x|y).bit_count()>=2 for x,y in combinations(rows,2))
def main(tabs,negative,out):
    residual={s.split()[1] for s in negative.read_text().splitlines()[1:]}
    output=['types\tquartet']; difficult=[]
    for t in (8,7,9,10,11):
        stat=Counter()
        for s in (tabs/f't{t}.tsv').read_text().splitlines()[1:]:
            text,_,_=s.split();g=tuple(map(int,text.split(',')))
            z=next((z for z in range(128) if z.bit_count()==4 and permits(g,z)),None)
            if z is None:
                assert not any(independent(g,q) for q in range(128) if q.bit_count()==4)
                difficult.append(text)
            else:assert independent(g,z)
            stat[z is not None]+=1
            if text in residual:
                assert z is not None
                output.append(f'{text}\t{z}')
        print(t,'internal Hall quartet',dict(stat),flush=True)
    assert len(output)==31
    (out/'witnesses.tsv').write_text('\n'.join(output)+'\n')
    (out/'no_internal_pair.tsv').write_text('\n'.join(difficult)+ ('\n' if difficult else ''))
if __name__=='__main__':main(*map(Path,sys.argv[1:]))
