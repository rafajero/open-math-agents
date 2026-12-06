"""Audit R105 by direct seven-subset search (R104 C++ implementation)."""
from search105 import *
from itertools import combinations
from contextlib import redirect_stdout
import subprocess

def marks(n,es):
    out,ind,comp=features(n,es)
    sinks=[v for v in range(n) if out[v]==0]
    internal={v for v in sinks if ind[v]>=2}
    assert len(set(comp))==1 and len(sinks)==4
    for pair in combinations(sinks,2):
        if not internal<=set(pair):continue
        missing=sorted(set(pair)-internal)
        yield pair,es+tuple((n+i,t) for i,t in enumerate(missing))

def star(n,es):
    out,_,_=features(n,es)
    return any(out[x]==4 and all(out[y]==0 for a,y in es if a==x) for x in range(n))

def audit(work):
    work.mkdir(exist_ok=True)
    with (work/'levels.log').open('w') as log,redirect_stdout(log):tabs=main()
    fs,fit,_,mins=classify()
    with (work/'masks.dat').open('w') as f:
        for key,es in fs.items():
            print(int(fit[key] is not None),mins.index(es)+1 if es in mins else 0,len(es),*(7*a+b for a,b in es),file=f)
    repaired=Counter();total=Counter()
    with (work/'queries.dat').open('w') as f:
        def query(n,es,negative):
            print(n,int(negative),len(es),*(a*n+b for a,b in es),file=f)
        for i,bad in enumerate(tabs):
            n=7+i
            for es in bad.values():
                query(n,es,True)
                o,ind,cc=features(n,es)
                if n<10 or sum(a+b>=2 for a,b in zip(o,ind))<5:continue
                assert o.count(0)==4 and len(set(cc))==1
                if star(n,es):total[n,'star']+=1;continue
                for pair,g in marks(n,es):
                    query(len(g)+1,g,False);repaired[n]+=1
            if n<14:
                for es in bad.values():
                    for _,g in extensions(n,es):query(n+1,g,canon(n+1,g) in tabs[i+1])
    exe=work/'audit'
    src=Path(__file__).resolve().parents[1]/'104/audit104.cpp'
    subprocess.run(['c++','-O3','-std=c++17',str(src),'-o',str(exe)],check=True)
    with (work/'queries.dat').open() as inp, (work/'direct.log').open('w') as log:
        subprocess.run([str(exe),str(work/'masks.dat')],stdin=inp,stdout=subprocess.DEVNULL,stderr=log,check=True)
    print('repair tests',sum(repaired.values()),sorted(repaired.items()),'star kernels',sum(total.values()),flush=True)
    print((work/'direct.log').read_text().strip())
if __name__=='__main__':audit(Path(sys.argv[1]))
