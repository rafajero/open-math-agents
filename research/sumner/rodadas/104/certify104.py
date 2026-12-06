"""Generate finite extension certificates. Run from any directory beside audit104.cpp."""
import sys, subprocess, tempfile
from pathlib import Path
from itertools import product
from contextlib import redirect_stdout
from search104 import features, canon, classify, main as census
D=Path(__file__).resolve().parent

def ordered(n,edges):
    adj=[[] for _ in range(n)]
    for a,b in edges:
        adj[a].append((b,'>')); adj[b].append((a,'<'))
    def walk(x,p):
        children=sorted((direction,walk(y,x)) for y,direction in adj[x] if y!=p)
        return '('+''.join(d+key for d,(key,vs) in children)+')',[x]+[v for d,(key,vs) in children for v in vs]
    seen=set();parts=[]
    for i in range(n):
        if i in seen: continue
        comp=walk(i,-1)[1]; seen.update(comp)
        parts.append(min(walk(v,-1) for v in comp))
    parts.sort()
    return ''.join(k for k,vs in parts),[v for k,vs in parts for v in vs]

def extensions(n,es):
    o,_,p=features(n,es)
    parts=[[v for v in range(n) if p[v]==mark] for mark in dict.fromkeys(p)]
    for choices in product(*[[-1]+c for c in parts]):
        ends=[c for c in choices if c>=0]
        if not ends and o.count(0)>=3:continue
        mask=sum(1<<i for i in ends)
        yield mask,es+tuple((n,i) for i in ends)

def code(vals,base):
    return sum(v*base**i for i,v in enumerate(vals))

def main(work):
    work.mkdir(exist_ok=True,parents=True)
    with (work/'levels.log').open('w') as out, redirect_stdout(out):
        big=census()
    tabs=[{'':()}]
    for n in range(1,7):
        nxt={}
        for es in tabs[-1].values():
            for m,g in extensions(n-1,es):nxt.setdefault(canon(n,g),g)
        tabs.append(nxt)
    tabs.extend(big)
    equations=[]; targets=[]
    maskfile=work/'masks.dat'
    with maskfile.open('w') as f:
        fs,fit,_,mins=classify()
        for k,es in fs.items():
            print(int(fit[k] is not None),mins.index(es)+1 if es in mins else 0,len(es),*(a*7+b for a,b in es),file=f)
    with (work/'queries.dat').open('w') as f:
        for n in range(21):
            to={k:(i,ordered(n+1,es)[1]) for i,(k,es) in enumerate(tabs[n+1].items())}
            for i,es in enumerate(tabs[n].values()):
                line=[]
                for mask,g in sorted(extensions(n,es)):
                    k,vs=ordered(n+1,g)
                    is_bad=k in to
                    rap=0
                    if is_bad:
                        index,vs0=to[k]; assert index < 128
                        relabel=[0]*(n+1)
                        for x,y in zip(vs,vs0):relabel[x]=y
                        assert {(relabel[x],relabel[y]) for x,y in g}==set(list(tabs[n+1].values())[index])
                        rap=1+index+128*code(relabel,n+1)
                    q=len(equations);equations.append([mask,rap])
                    print(n+1,int(is_bad),len(g),*(a*(n+1)+b for a,b in g),file=f)
                    line.append(q)
                targets.append((n,i,es,line))
    exe=work/'audit-bin'
    subprocess.run(['c++','-O3','-std=c++17',str(D/'audit104.cpp'),'-o',str(exe)],check=True)
    with (work/'queries.dat').open() as inp,(work/'answers.dat').open('w') as out, (work/'audit.log').open('w') as log:
        subprocess.run([str(exe),str(maskfile)],stdin=inp,stdout=out,stderr=log,check=True)
    answers=(work/'answers.dat').read_text().splitlines()
    assert len(answers)==len(equations)
    spectra={}
    for line,(mask,tag) in zip(answers,equations):
        positive,ng,ob,*vs=map(int,line.split())
        assert positive==(tag==0)
    # Short independent per-order report: universal positive certificates; all
    # terminal subsets of each failed graph were explicitly inspected by C++.
    for n,t in enumerate(tabs[7:],7):
        if n>13:break
        buckets={}
        for k,es in t.items():
            o,ind,p=features(n,es)
            if len(set(p))!=1 or o.count(0)!=3 or sum(o[v]==0 and ind[v]==1 for v in range(n))!=2:continue
            from search104 import shape
            group=shape(o,es)
            buckets.setdefault(group,[]).append((sum(a+b>=2 for a,b in zip(o,ind)),es))
        for group,items in sorted(buckets.items()):
            spectra[n,group]=len(items),max(k for k,es in items)
    with (work/'certs.txt').open('w') as out:
        for n,i,es,positions in targets:
            vals=[]
            for pos in positions:
                mask,tag=equations[pos]; proof=list(map(int,answers[pos].split()))
                vals.append(-tag if tag else code(proof[3:],n+1))
            print(n,i,','.join(str(a*n+b) for a,b in es) or '-',','.join(map(str,vals)),file=out)
        for i,es in enumerate(tabs[21].values()):
            print(21,i,','.join(str(a*21+b) for a,b in es),'-',file=out)
    print('levels',[(n,len(t)) for n,t in enumerate(tabs)])
    print((work/'audit.log').read_text(),end='')
    print('scope',spectra)
if __name__=='__main__': main(Path(sys.argv[1]))
