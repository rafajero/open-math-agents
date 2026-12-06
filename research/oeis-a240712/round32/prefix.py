"""First flank crossing in nested prefixes. Reuse R30/R31 scoring on the same controls."""
from collections import Counter
from pathlib import Path
import csv, sys
OUT=Path(__file__).resolve().parent
sys.path.insert(0,str(OUT.parent/'round31'))
from audit import t,direction_bound

def run():
    samples=[]
    for row in csv.DictReader((OUT.parent/'round31/directional.csv').open()):
        if int(row['n'])>=27001 and all(int(row['available_'+s])<int(row['deficit_'+s]) for s in ('lower','upper')):
            samples.append(int(row['n']))
    assert len(samples)==42
    rows=[]
    for n in samples:
        ms,_,cond=t.run_n(n,t.A[:32]); qs=[cond[1],cond[3]]; gs=[ms[3][1],ms[3][3]]
        assert max(qs)<=0
        for k in range(33,len(t.A)+1):
            a=t.A[k-1]
            if a>2*n+4:raise AssertionError(n)
            ms,_,cond=t.run_n(n,t.A[:k]);now=[cond[1],cond[3]];g=[ms[3][1],ms[3][3]]
            if max(now)>0:
                for u in range(2):
                    if now[u]<=0:continue
                    S=2*n-12+12*u;b=S-a
                    p=[int(t.P[b+i]) for i in (0,6,12)]
                    dg=g[u]-gs[u];dm=now[u]-qs[u]-dg
                    assert sum(p)>=2 and dg in (0,1) and dm in (0,1)
                    rows.append((n,k,a,S,b,*p,qs[u],now[u],dg,dm))
                break
            qs,gs=now,g
    with (OUT/'crossings.csv').open('w',newline='') as f:
        w=csv.writer(f);w.writerow('n rank a S b left mid right previous after baseline_gain midpoint_gain'.split());w.writerows(rows)
    print('rank range',min(r[1] for r in rows),max(r[1] for r in rows),'rows',len(rows),'gains',Counter(r[-2:] for r in rows))
    print('latest',max(rows,key=lambda r:r[1]))
    n=27344;S=2*n;y=t.cutoff(n);_,lines,_=t.run_n(n,t.A[:32]);_,_,big,_,_,jump,*_=lines[3]
    gate=[a for a in t.A[:32] if t.rough(S-a,y) and t.rough(S-a+12,y) and
          (t.P[S-a] or t.P[S-a+12] or (S-a in big and S-a not in jump))]
    v=sorted(a for a in gate if t.rough(S-a+6,y))
    vals=[direction_bound(S,y,grp) for grp in (v,v[:len(v)//2],v[len(v)//2:])]
    print('27344 upper',[(a,S-a+6,bool(t.P[S-a+6])) for a in v],'one interval vs two consecutive halves',vals)
    assert vals[0]==0 and sum(vals[1:])>=1
if __name__=='__main__':run()
