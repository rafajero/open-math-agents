"""All unlabelled oriented forests on seven vertices; arc-minimal failures in P7."""
from itertools import permutations, combinations
from collections import Counter
import csv
from pathlib import Path

def canon(n, edges):
    adj = [[] for _ in range(n)]
    for a,b in edges:
        adj[a].append((b,'>'))
        adj[b].append((a,'<'))
    def tree(x,p,seen):
        seen.add(x)
        return '('+''.join(sorted(d+tree(y,x,seen) for y,d in adj[x] if y!=p))+')'
    seen=set()
    parts=[]
    for i in range(n):
        if i not in seen:
            comp=set()
            tree(i,-1,comp)
            seen.update(comp)
            parts.append(min(tree(j,-1,set()) for j in comp))
    return ''.join(sorted(parts))

def forest_types(n):
    level={canon(1,[]):()}
    for k in range(1,n):
        nxt={}
        for es in level.values():
            for extra in [()]+[((i,k),) for i in range(k)]+[((k,i),) for i in range(k)]:
                f=es+extra
                nxt.setdefault(canon(k+1,f),f)
        level=nxt
    return level

def paley(u,v):
    return (v-u)%7 in (1,2,4)

def embeddings(edges):
    # Translations allow fixing the image of vertex 0 at 0.
    for rest in permutations(range(1,7)):
        p=(0,)+rest
        if all(paley(p[u],p[v]) for u,v in edges):
            return p
    return None

def classify():
    fs=forest_types(7)
    fits={k:embeddings(es) for k,es in fs.items()}
    minimal=[]
    counts=Counter()
    for k,es in fs.items():
        ok=fits[k] is not None
        counts[len(es),ok]+=1
        if not ok and all(fits[canon(7,es[:i]+es[i+1:])] is not None for i in range(len(es))):
            minimal.append(es)
    return fs,fits,counts,minimal

if __name__=='__main__':
    fs,fits,c,minimal=classify()
    print("arcs, fitting, failing",[(i,c[i,True],c[i,False]) for i in range(7)])
    print("total",len(fs),"fitting",sum(p is not None for p in fits.values()),"minimal failures",len(minimal))
    for es in minimal:
        print(' '.join(f'{a}>{b}' for a,b in es))
    with Path(__file__).with_name('forests.tsv').open('w') as out:
        w=csv.writer(out,delimiter='\t',lineterminator='\n')
        w.writerow(['edges (vertices 0..6)','embedding in Paley7','minimal obstruction'])
        for k,es in fs.items():
            w.writerow([' '.join(f'{a}>{b}' for a,b in es),' '.join(map(str,fits[k] or ())),int(es in minimal)])
