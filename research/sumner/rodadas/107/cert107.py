"""Write Lean witnesses for every reachable 3- or 4-component boundary marking."""
from ports107 import *
def generate(dest):
    dest.mkdir(parents=True,exist_ok=True)
    header=['import Sumner_Ports107','open SumnerLocal.Round107.Ports',
        'set_option maxHeartbeats 300000000','set_option maxRecDepth 100000','set_option linter.hashCommand false']
    written=0;markings=0;certs=0
    reps=[s for s in range(128) if rep(s)==s]
    with (Path(__file__).resolve().parents[1]/'103/forests.tsv').open() as f:
        tab=list(csv.reader(f,delimiter='\t'))[1:]
    for arcs,base,_ in tab:
        es=[tuple(map(int,a.split('>'))) for a in arcs.split()]
        if not base or len(es) not in (3,4):continue
        comp=[{i} for i in range(7)]
        for a,b in es:
            u=next(x for x in comp if a in x);v=next(x for x in comp if b in x)
            comp.remove(v);u.update(v)
        valid=[p for p in permutations(range(7)) if all(pal(p[a],p[b]) for a,b in es)]
        rows=[]
        for z in range(128):
            if not all(sum(z>>i&1 for i in part)==1 for part in comp):continue
            if sum(not any(a==i for a,b in es) and (z>>i&1)+sum(b==i for a,b in es)==1 for i in range(7))>2:continue
            ports=[i for i in range(7) if z>>i&1];targets={}
            for p in valid:
                colored=mask(p[i] for i in ports)
                if colored in reps:targets[colored]=sum(v*7**i for i,v in enumerate(p))
            assert targets
            rows.append((z,sorted(targets.items())));markings+=1;certs+=len(targets)
        line=f'theorem shape_{written} : checkMarks {es} {rows} = true := by decide'
        if written%12==0:buf=header.copy()
        buf.extend([line,f'#print axioms shape_{written}'])
        (dest/f'Ports{written//12}.lean').write_text('\n'.join(buf)+'\n')
        written+=1
    print('Lean verification: forest representatives',written,'admissible markings',markings,'explicit colourings',certs)
if __name__=='__main__':generate(Path(sys.argv[1]))
