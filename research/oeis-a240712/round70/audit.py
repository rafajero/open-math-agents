"""Independent direct-prime audit and comparison of signed certificates."""
import csv,json
from collections import Counter
from math import isqrt
from pathlib import Path
from bands import sieve
D=Path(__file__).parent
P=sieve(2201000)
def trial(n):return n>=2 and all(n%d for d in range(2,isqrt(n)+1))
def solve(T,mode):
    signs=(-12,-6,6,12); flags=[0]*4;first=4097
    for a in signs:
        for b in signs:
            if not mode and a!=-b:continue
            cut=3 if mode==4 else 5 if mode==5 else 1
            def limit(h):
                omitted=[r for r in range(2,130) if trial(r) and r>cut and (T+(h if mode else 0))%r and (not mode or (T+h+b)%r)]
                k,l=omitted[:2]
                return k*k if mode==1 else k*l if mode==2 else k**3
            for x in range(max(2,2-a),min(4097,4097-a,limit(0),limit(a)-a)):
                q=T-x
                if not all(trial(v) for v in [x,x+a,q,q+b]):continue
                first=min(first,x)
                if b==-a:flags[0]=1;break
                if b==a:flags[1]=1;break
                flags[2]=1
                if all(not trial(v) for v in (x-abs(b),x+abs(b),q-abs(a),q+abs(a))):
                    flags[3]=1;break
    return flags+[first if first<4097 else 0]

def run():
    rpt={};rank={};controls={};rows=0
    with (D/'orient.csv').open() as f:
        for row in csv.DictReader(f):
            t,mode,*v=map(int,row.values());start=200002 if t<1000000 else 2100002
            if (t-start)//2 in (0,1,17,89,500,1031,4992,7765,9999):
                assert solve(t,mode)==v,(t,mode)
            c=rpt.setdefault(str((start,mode)),Counter())
            same,shift,mix,pure,x=v;win=bool(x)
            for name,ok in zip(('wins','central','shifted','mixed','pure','mixed_only','non3_wins','both_hom_mixed'),
                               (win,same,shift,mix,pure,mix and not(same or shift),win and t%3!=0,(same or shift) and mix)):
                c[name]+=int(bool(ok))
            if x>c['max_first']:c['max_first']=x;c['target_max']=t
            if mode==5 and not win and start==2100002:
                # Independent unrestricted homogeneous search for the unsolved sample.
                for a in range(2,t//2):
                    if P[a] and P[a+6] and P[t-a-6] and P[t-a]:
                        controls[t]=(a,t-a-6);break
            rows+=1
    out={'rows':rows,'counts':rpt,'uncovered_paid5_fresh_homogeneous_controls':controls}
    print(json.dumps(out))
if __name__=='__main__':run()
