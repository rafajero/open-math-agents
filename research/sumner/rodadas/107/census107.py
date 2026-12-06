"""Enumerate multisets of positive types at cut 25 that block all Paley quartets."""
from collections import Counter
from itertools import combinations_with_replacement
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/'102'))
from cut102 import choices, kill, reserves, mask, classes

quartets={q for q in reserves if q.bit_count()==4}
sextets=set(reserves)-quartets
positive=sorted(s for s in choices if s<127)
def cost(s):return 7-s.bit_count()
def minimal():
    cores=set()
    def visit(rem,possible,budget,path):
        if not rem:
            if all(any(sum(q in kill[t] for t in path)==1 for q in quartets&kill[s]) for s in path):
                cores.add(tuple(sorted(path)))
            return
        opts={s for s in possible if kill[s]&rem and cost(s)<=budget}
        z=min(rem,key=lambda q:sum(q in kill[s] for s in opts))
        for s in sorted(t for t in opts if z in kill[t]):
            opts.remove(s)
            visit(rem-kill[s],{t for t in opts if t&s},budget-cost(s),path+[s])
    visit(quartets,set(positive),25,[])
    return cores
def fillings(amount,count):
    if count==0:
        if amount==0:yield ()
        return
    for gs in combinations_with_replacement([s for s in positive if cost(s)<=amount-count+1],count):
        if sum(map(cost,gs))==amount:yield gs
actions=[[mask((a*i+b)%7 for i in range(7) if s>>i&1) for s in range(128)]
         for a in (1,2,4) for b in range(7)]
def orbit(g):return {tuple(sorted(p[x] for x in g)) for p in actions}
def main(folder):
    folder.mkdir(exist_ok=True,parents=True)
    cores=minimal()
    print('minimal cores (cut,size,count)',sorted(Counter((sum(map(cost,g)),len(g)) for g in cores).items()),flush=True)
    counts=Counter()
    for t in (8,9,10,11,7):
        labelled=set()
        for n,sz in sorted(set((sum(map(cost,g)),len(g)) for g in cores)):
            if not 0<=t-sz<=25-n:continue
            extras=list(fillings(25-n,t-sz))
            for g in (g for g in cores if len(g)==sz and sum(map(cost,g))==n):
                for ex in extras:
                    if all(s&u for s in ex for u in g) and all(s&u for s in ex for u in ex):
                        labelled.add(tuple(sorted(g+ex)))
        seen=set()
        with (folder/f't{t}.tsv').open('w') as out:
            print('types\tsextets\torbit',file=out)
            for g in sorted(labelled):
                if g in seen:continue
                orb=orbit(g)
                assert orb<=labelled;seen.update(orb)
                left=sorted(sextets-set.union(*(kill[s] for s in g)))
                counts[t,len(left),'orbits']+=1;counts[t,len(left),'labelled']+=len(orb)
                print(','.join(map(str,g)),','.join(map(str,left)) or '-',len(orb),sep='\t',file=out)
        print('t',t,[(s,counts[t,s,'labelled'],counts[t,s,'orbits']) for s in range(8) if counts[t,s,'orbits']],flush=True)
    # The most restrictive eight-positive configurations are precisely the
    # cut-24 cores extended by one arbitrary cost-one vertex.
    old,_=classes()
    ext={tuple(sorted(g+(s,))) for g in old for s in positive if cost(s)==1}
    with (folder/'t8.tsv').open() as f:
        next(f);observed=set()
        for line in f:
            gs,left,_=line.split()
            if left=='-':observed.update(orbit(tuple(map(int,gs.split(',')))))
    assert observed==ext
    print('all 21 blocked: cut-24 plus cost-one, labelled',len(ext))
if __name__=='__main__':main(Path(sys.argv[1]))
