import sys,json,itertools
from pathlib import Path
from collections import Counter
p=Path(__file__).resolve().parent
sys.path.insert(0,str(p.parent/'R24156'));sys.path.insert(0,str(p.parent/'R24154'))
from generate56 import records,graphs,pat,match,rows
from verify import canonical,freeze,components
from rows56 import raw
bounds={freeze(s):(h,i) for i,s,h,*_ in records('bounds.jsonl')}
def forest(V,E):
    F={e for e in E if set(e)<=V};return bounds.get(canonical(V,F),(100,None))
def options(V,E):
    for x in V:
        parts=[set(),set()]
        for c in components(V-{x},{e for e in E if x not in e}):
            b=next(int(a==x) for a,z in E if x in (a,z) and c.intersection((a,z)))
            parts[b]|=c
        (a,l),(b,r)=[forest(t,E) for t in parts]
        for d in [5,14]:
            if a+d<20 and b<=d:return ('one',x,l,r,d)
    for x,y in E:
      for source, target in ((5,14),(14,5)):
        S=[set() for _ in range(4)];roots={x,y}
        for c in components(V-roots,{e for e in E if not roots.intersection(e)}):
            j=next(2*int(z==y)+int(a==z) for a,b in E for z in roots if z in (a,b) and c.intersection((a,b)))
            S[j]|=c
        cap=[19-source,source-1,18-target,target]
        bs=[forest(s,E) for s in S]
        for order in itertools.permutations(range(4)):
            used=0
            for i in order:
                if bs[i][0] and bs[i][0]+used>cap[i]:break
                used+=len(S[i])
            else:return ('pair',x,y,source,target,[j for h,j in bs],order)
    return ('miss',)
def main():
 tally=Counter();results=[]
 for n,arcs,k,choices in records('pivots.jsonl'):
    if n!=11:continue
    missing=[d for d in range(5,15) if not any(rows[l][2]+d<20 and rows[r][2]<=d for _,_,l,r in choices)]
    if missing!=[5,14]:continue
    E=set(map(tuple,arcs))
    for j,t in enumerate(k):E.add((t//2,6+j) if t%2 else (6+j,t//2))
    cert=options(set(range(11)),E);tally[(cert[0], cert[3] if cert[0]=='pair' else 0)]+=1
    results.append([arcs,k,cert])
 (p/'certs.json').write_text(json.dumps(results,separators=(',',':')))
 print(tally)
if __name__=='__main__':main()
