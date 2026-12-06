"""Replay each proof by pessimistic adjacency counts; exhaust all reserves on
the saved counterorientation for a negative result."""
from itertools import combinations
from pathlib import Path
import subprocess,sys
from search108 import data
P=[sum(1<<((i+d)%7) for d in (1,2,4)) for i in range(7)]
def audit(g,skip,cap,line):
    t=len(g); n=7+t; pairs=list(combinations(range(t),2));ok,num,bad,*proof=map(int,line.split())
    r=[P[i]+sum(1<<(7+w) for w,s in enumerate(g) if not s>>i&1) for i in range(7)]+list(g)
    def valid(z):
        j=z.bit_count()//2
        return z.bit_count() in (4,6) and (z&127).bit_count()>=j and (z>>7).bit_count()<=cap and not (skip>=0 and z>>(7+skip)&1) and all(z>>x&1 or (row&z).bit_count()>=j for x,row in enumerate(r))
    if ok:
        seq=iter(proof)
        def visit(seen):
            k=next(seq)
            if k>=0:
                assert k<1<<n and valid(k);return
            i=-1-k;assert i not in seen
            a,b=pairs[i];a+=7;b+=7
            for x,y in ((a,b),(b,a)):
                r[x]|=1<<y
                visit(seen|{i})
                r[x]^=1<<y
        visit(set());assert next(seq,None) is None and len(proof)==num
    else:
        for i,(a,b) in enumerate(pairs):
            if not bad>>i&1:a,b=b,a
            if a!=skip:r[7+a]|=1<<(7+b)
        assert not any(valid(sum(1<<v for v in z)) for k in (4,6) for z in combinations(range(n),k))
    return ok,num,bad
def run(tabs,exe,out):
    rows=[];leaves=0
    for t in (8,7):
        for g in data(tabs/f't{t}.tsv'):
            stages=[(3,next(i for i,s in enumerate(g) if s.bit_count()==6))] if t==8 else []
            stages.extend((k,-1) for k in (1,2,3))
            for cap,skip in stages:
                inp=' '.join(map(str,(cap,skip,t,*g)))+'\n'
                line=subprocess.run([str(exe),'--certificate'],input=inp,text=True,check=True,capture_output=True).stdout
                ok,num,ori=audit(g,skip,cap,line)
                if ok:
                    leaves+=(num+1)//2;break
            if not ok:rows.append((t,g,ori))
    (out/'obstructions.tsv').write_text('t\ttypes\torientation\n'+''.join(f"{t}\t{','.join(map(str,g))}\t{o}\n" for t,g,o in rows))
    print('audited positive certificate leaves',leaves,'negative complete matrices',len(rows))
if __name__=='__main__':run(*map(Path,sys.argv[1:]))
