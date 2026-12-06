from itertools import combinations,product
from pathlib import Path
from forests103 import canon, classify, paley
from terminal103 import terminal_embedding

def main():
    fs,fits,_,minimal=classify()
    # Independent positive census: enumerate arc subsets of the fixed host.
    host=[(x,y) for x in range(7) for y in range(7) if paley(x,y)]
    positive=set()
    for k in range(7):
        for subset in combinations(host,k):
            part=list(range(7))
            for a,b in subset:
                i,j=part[a],part[b]
                if i==j: break
                part=[i if t==j else t for t in part]
            else:
                positive.add(canon(7,subset))
    assert positive=={key for key,img in fits.items() if img is not None}
    # Independent size of the full universe via labelled forest counts.
    from math import comb, factorial
    labelled=[1]
    for n in range(1,8):
        labelled.append(sum(comb(n-1,k-1)*(1 if k==1 else k**(k-2)*2**(k-1))*labelled[n-k] for k in range(1,n+1)))
    from itertools import permutations
    masses=0
    for es in fs.values():
        st=set(es)
        a=sum(all((p[x],p[y]) in st for x,y in es) for p in permutations(range(7)))
        masses+=factorial(7)//a
    assert labelled[7]==masses
    print('Independent positive census:',len(positive),'of',len(fs),'unlabelled;',masses,'labelled oriented forests.')
    # For all connected shapes of orders 7 and 8, compare DP against explicit terminal blocks.
    trees={canon(1,[]):()}
    for n in range(2,9):
        nxt={}
        for es in trees.values():
            for u in range(n-1):
                for edge in [(u,n-1),(n-1,u)]:
                    f=es+(edge,)
                    nxt.setdefault(canon(n,f),f)
        trees=nxt
        if n<7: continue
        tally=[0,0]
        for es in trees.values():
            witness=terminal_embedding(n,es)
            if witness is not None:
                d=dict(witness)
                assert len(d)==len(set(d.values()))==7
                assert all(a not in d or (b in d and paley(d[a],d[b])) for a,b in es)
            def accepts(S):
                s=set(S)
                if any(a in s and b not in s for a,b in es):return False
                lab={x:i for i,x in enumerate(S)}
                return canon(7,[(lab[a],lab[b]) for a,b in es if a in s]) in positive
            assert (witness is not None)==any(accepts(S) for S in combinations(range(n),7))
            two=sum(sum(v in e for e in es)==1 and all(a!=v for a,b in es) for v in range(n))==2
            if two: tally[witness is not None]+=1
        print('DP vs subset census, n =',n,'all',len(trees),'two sink leaves fail/fit',*tally)
    cases={}
    for pars in product(*(range(i) for i in range(1,5))):
        es=[(i+1,p) for i,p in enumerate(pars)]+[(0,5),(0,6)]
        cases.setdefault(canon(7,es),(pars,terminal_embedding(7,es) is not None))
    print('Rooted four-vertex prefixes:',list(cases.values()))
    assert len(cases)==9 and {p for p,v in cases.values() if not v}=={(0,0,0,0),(0,1,1,1)}

if __name__=='__main__': main()
