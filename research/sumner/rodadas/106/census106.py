"""Certify the five-sink census by growth, then restore the three internal sinks."""
from collections import Counter
from itertools import combinations
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/'105'))
from eight105 import code, edge_text, extensions, features, ordered, witness

def restore(es):
    out,ind,component=features(8,es)
    count=len(set(component))
    assert [v for v in range(8) if not out[v]]==list(range(5)) and count in (1,2)
    for marked in combinations(range(5),3):
        if any(ind[t]>1 for t in range(5) if t not in marked):continue
        slots=[s for s in range(5) for _ in range(max(0,1+(s in marked)-ind[s]))]
        destinations=sorted(set(slots))
        exceptions=[()]
        if count==2:
            exceptions += [(t,) for t in destinations]
            exceptions += [(s,t) for s,t in combinations(destinations,2) if component[s]!=component[t]]
        for exc in exceptions:
            units=slots.copy()
            for t in exc:units.remove(t)
            n=8+len(units)
            g=es+tuple((8+j,t) for j,t in enumerate(units))
            if len(exc)==2:
                g+=tuple((n,t) for t in exc)
                n+=1
            yield n,g,count,marked,exc

def header(n):
    return ['import Sumner_Census106','open SumnerLocal.Round104.Census SumnerLocal.Round106.Census',
            'set_option maxHeartbeats 300000000','set_option maxRecDepth 100000',
            'set_option linter.hashCommand false',f'namespace Five{n}']

def graphrows(n,es):
    return [sum(1<<b for a,b in es if a==i) for i in range(n)]

def generate(dest):
    dest.mkdir(exist_ok=True,parents=True)
    level=[()];audit=[];expected=[[0]*5]
    for n in range(5,8):
        nxt=[]; owners={};ids={};cases=[];pos=0
        for es in level:
            row=[]
            for _,g in sorted(extensions(n,es)):
                k,order=ordered(n+1,g)
                if k not in owners:
                    w=witness(n+1,g)
                    owners[k]=(order,w)
                    if w is None:ids[k]=len(nxt);nxt.append(g)
                other,w=owners[k]
                relabel=dict(zip(order,other))
                if w is not None:
                    inv={b:a for a,b in relabel.items()}
                    row.append(code([inv[v] for v in w],n+1));pos+=1
                else:
                    assert ids[k]<128
                    row.append(-1-ids[k]-128*code([relabel[i] for i in range(n+1)],n+1))
                audit.append((n+1,g,w is None))
            cases.append(row)
        assert [graphrows(n,g) for g in level]==expected
        expected=[graphrows(n+1,g) for g in nxt]
        src=header(n)+['def nextLevel : List Graph := '+str(expected)]
        for i,(es,cs) in enumerate(zip(level,cases)):
            src.append(f'theorem case_{i} : check {n} {edge_text(es)} nextLevel {cs} = true := by decide')
        finish(dest,n,src,len(level))
        print('from order',n,'sources',len(level),'extensions',sum(map(len,cases)),'positive',pos,'next',len(nxt))
        level=nxt
    assert [graphrows(8,g) for g in level]==expected
    src=header(8); stats=Counter(); prefix=Counter()
    for i,es in enumerate(level):
        certs=[];nc=len(set(features(8,es)[2]));prefix[nc]+=1
        for n,g,cc,marked,exc in restore(es):
            w=witness(n,g)
            assert w is not None,(i,marked,exc)
            certs.append(code(w,n));stats[cc,len(exc)]+=1
            audit.append((n,g,False))
        src.append(f'theorem case_{i} : restored {edge_text(es)} {certs} = true := by decide')
    finish(dest,8,src,len(level))
    print('eight-vertex representatives by components',sorted(prefix.items()))
    print('restorations by (components, exceptional incidences)',sorted(stats.items()),'total',sum(stats.values()))
    with (dest/'queries.dat').open('w') as f:
        for n,g,neg in audit:print(n,int(neg),len(g),*(a*n+b for a,b in g),file=f)

def finish(dest,n,src,count):
    src += [f'#print axioms case_{i}' for i in range(count)]+[f'end Five{n}']
    (dest/f'Five{n}.lean').write_text('\n'.join(src)+'\n')

if __name__=='__main__':generate(Path(sys.argv[1]))
