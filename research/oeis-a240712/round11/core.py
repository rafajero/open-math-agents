from itertools import combinations
from math import gcd
P=510510
n=6639326
left=8152511
edges=[]
for x in range(left+1,left+780):
    for j in range(4):
        y=2*n-x-6*j
        if all(gcd(v,P)==1 for v in (x,x+6,y,y+12)):
            edges.append((x-left,j))
def slots(e):
    i,j=e
    return ({i,i+6},{i+6*j,i+6*j+12})
def covers(es,q=0):
    rows=[tuple([{z%q if q else z for z in vals} for vals in slots(e)]) for e in es]
    aa=set.union(*(r[0] for r in rows));bb=set.union(*(r[1] for r in rows))
    return [(a,b) for a in sorted(aa) for b in sorted(bb) if all(a in u or b in v for u,v in rows)]
if __name__=='__main__':
    print('offsets relative to the preceding survivor:',edges)
    for k in range(1,len(edges)+1):
        cores=[e for e in combinations(edges,k) if not covers(e)]
        if cores:break
    print('minimum size, count, first:',k,len(cores),cores[0])
    print('all modular covers of whole void:',covers(edges,19))
    for e in cores[0]:print(e,slots(e), [[v%19 for v in sorted(V)] for V in slots(e)])
    for s in (1,156):
        local=[e for e in edges if s<=e[0]<s+624]
        print(s,len(local), covers(local,19))
