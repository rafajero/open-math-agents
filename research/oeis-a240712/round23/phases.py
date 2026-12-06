"""Compute exact short path maxima and certify long-run means on the mod-35 graph."""
from loss import *
sys.path.insert(0,str(ROOT.parent/'round22'))
from mod5 import read_edges,masks
from fractions import Fraction
def graph(r,m):
    layers=[]
    for k in range(m):
        x=6*k%m;es=[]
        for s,t,w in read_edges():
            u,v=masks(s,t)
            if any(((u>>i&1) and any((x+6*i)%q==0 for q in ([5] if m==5 else [5,7]))) or ((v>>i&1) and any((2*r-x-6*i)%q==0 for q in ([5] if m==5 else [5,7]))) for i in range(4)):continue
            es.append((s,t,w))
        layers.append(np.array(es).T)
    return layers
def calc(r,m):
    E=graph(r,m);short={}
    for k in range(m):
        dp=np.zeros(64,dtype=int)
        for L in range(1,5):
            s,t,w=E[(k+L-1)%m];d=np.full(64,-10000);np.maximum.at(d,t,dp[s]+w);dp=d
            short[6*k%m,L]=int(d.max())
    if m==5:return short,None
    B=np.full((64,64),-100000);np.fill_diagonal(B,0)
    for s,t,w in E:
        d=np.full_like(B,-100000)
        for v in set(t):
            hit=t==v;d[:,v]=np.max(B[:,s[hit]]+w[hit],axis=1)
        B=d
    # Karp's formula on the block of reachable/recurrent phase-zero endpoints.
    V=np.flatnonzero((B[0,:]>-50000)&(B[:,0]>-50000));B=B[np.ix_(V,V)];N=len(V)
    F=[np.zeros(N,dtype=int)]
    for _ in range(N):F.append((F[-1][:,None]+B).max(axis=0))
    block=max(min(Fraction(int(F[N][j]-F[k][j]),N-k) for k in range(N)) for j in range(N));ratio=block/m
    a,b=ratio.numerator,ratio.denominator
    # Independent upper certificate on ALL vertices, also catches omitted components.
    pot=np.zeros((m,64),dtype=int)
    for _ in range(64*m+1):
        before=pot.copy()
        for k,(s,t,w) in enumerate(E):np.maximum.at(pot[(k+1)%m],t,pot[k,s]+b*w-a)
        if np.array_equal(before,pot):break
    else:raise AssertionError('positive cycle')
    arcs={}
    for k,(s,t,w) in enumerate(E):
        for z,y,h in zip(s,t,w):
            if pot[k,z]+b*h-a==pot[(k+1)%m,y]:
                arcs.setdefault((k,int(z)),[]).append(((int((k+1)%m),int(y)),int(h)))
    live=set(arcs)
    while True:
        d={z for z in live if any(y in live for y,h in arcs[z])}
        if live==d:break
        live=d
    z=min(live);seen={};path=[]
    while z not in seen:
        seen[z]=len(path);y,h=next((y,h) for y,h in arcs[z] if y in live);path.append(h);z=y
    cycle=path[seen[z]:];assert b*sum(cycle)==a*len(cycle)
    return short,dict(r=r,a=a,b=b,C=int(pot.max()),period=len(cycle))
if __name__=='__main__':
    short5={r:calc(r,5)[0] for r in range(5)};short35={};out=[]
    for r in range(35):
        short35[r],rec=calc(r,35);out.append(rec)
    dump('mod35.csv',out)
    print(Counter((r['a'],r['b']) for r in out))
    counts=Counter()
    for row in csv.DictReader((ROOT/'holdout.csv').open()):
        r={k:int(v) for k,v in row.items()};n,x,L=r['n'],r['x'],r['L']
        old=r['need']-1;five=short5[n%5][x%5,L];new=short35[n%35][x%35,L] if x>7 else five
        for key,s in [('actual',r['S']),('corrected',r['corrected_margin']+r['need'])]:
            for label,t in [('old',old),('five',five),('both',new)]:counts[key,label]+=int(s>t)
            counts[key,'strict7']+=int(s>new and s<=five)
    print(counts)
