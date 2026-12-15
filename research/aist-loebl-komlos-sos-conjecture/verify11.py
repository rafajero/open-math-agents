"""LKS-11. Explicit hosts beyond the size bound and complete injective copies.
All hosts and mappings below are represented by their defining integer formulas.
"""
from hashlib import sha256
import json

def witness(r,ell):
    k=20*r
    h=k-r+1
    u=(67*r+10)//11
    v=k-1
    n=h+u+4*v+5*k
    assert 2<=ell<r and k%ell==0
    # Labels: (block,index); X is block 0. The other blocks are
    # one K_{u,k} and four K_{v,k} with odd high sides. No edge of X touches
    # either low side. Every vertex of X also sees r-4 cyclic neighbors on side 1 and a distinct neighbor on each other high side.
    assert h+u+4*v>=5*k and 4*h<=n and k>u>=r>=5 and v>=h
    # Every high outside X has at most r*ceil(h/u) high neighbors.
    # Thus X is the maximum core with minimum k-r among high vertices.
    assert r*((h+u-1)//u)<k-r and (h-1)+r==k
    blocks=[h,u,k]+4*[v,k]
    def adj(x,y):
        (a,i),(b,j)=sorted([x,y])
        return (a==b==0 and i!=j) or (a%2==1 and b==a+1) or (a==0 and b in (3,5,7,9) and i==j) or (
            (a,b)==(0,1) and (j-i)%u<r-4)
    # Four distinct outside neighbors per selected vertex, injective on X.
    # Even restricting to X and its neighborhood cannot give the quarter bound.
    assert all(adj((0,x),(a,x)) for x in range(h) for a in (3,5,7,9))
    # A subdivided star with ell legs; one leg is longer to carry s inner positions.
    s=r-ell
    lengths=[s+2]+[2]*(ell-1)
    for p in range(k-sum(lengths)): lengths[1+p%(ell-1)]+=1
    f=[(0,0)]
    edges=[]
    start=1
    for i,l in enumerate(lengths):
        prev=0
        for j in range(l):
            if i==0 and j>0:
                ans=(1,(1+j//2)%u) if j%2 else (2,j//2-1)
            elif j<l-1:
                ans=(0,start)
                start+=1
            else:
                ans=(3,f[prev][1])
            assert 0<=ans[1]<blocks[ans[0]] and adj(f[prev],ans)
            edges.append((prev,len(f)))
            prev=len(f)
            f.append(ans)
    assert start==h and len(edges)==k and len(f)==len(set(f))==k+1
    return dict(q=3,k=k,n=n,graph=f'X joined cyclically to K({u},{k}), plus four joined K({v},{k}), r={r}',
                tree='spider '+str(lengths),copy=json.dumps(f),label='all vertices and edges checked',
                diameter=sum(sorted(lengths)[-2:]),leaves=ell,deficit=s,
                digest=sha256(str((f,edges)).encode()).hexdigest())
def examples():
    for r in (5,6,10,12,20,30,60,90,120):
        for ell in [2,3,4,5,6,8,10,12,15,20,30]:
            if ell<r and (20*r)%ell==0: yield witness(r,ell)
if __name__=='__main__':
    ls=list(examples())
    print(len(ls),'copies, largest k',max(x['k'] for x in ls))
