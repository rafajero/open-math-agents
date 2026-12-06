"""Direct, independent audit on both minimum-margin targets."""
from math import isqrt
def prime(p):return p>=2 and all(p%q for q in range(2,isqrt(p)+1))
def audit(n):
    a,b,C=((37,10,27) if n%5 in (1,4) else (17,5,13 if n%5==0 else 20))
    pp={p for p in range(2,2*n+7) if prime(p)}
    keep={p for p in range(2,2*n+1) if all(p==q or p%q for q in [2,3,5,7,11,13,17])}
    xs=range(6,n-17);w=isqrt(n);blocks={}
    def halves(x):return [[v+6*i for i in range(4)] for v in [x,2*n-18-x]]
    D={}
    for x in xs:
        A,B=halves(x);D[x]=sum(i+j in range(1,6) and v in keep and z in keep for i,v in enumerate(A) for j,z in enumerate(B))
    for x in xs:
        for l in range(1,5):
            if x+6*(l-1)>n-18:continue
            k=(x-6)//w;blocks[k]=max(blocks.get(k,(-10**6,0,0)),(b*sum(D[x+6*i] for i in range(l))-a*l-C,-l,-x))
    supports=[];margins=[]
    for _,ml,mx in blocks.values():
        S=set();total=0
        for k in range(-ml):
            A,B=halves(-mx+6*k);S.update(A+B)
            for i,p in enumerate(A):
                for j,q in enumerate(B):
                    if not 1<=i+j<=5 or p not in keep or q not in keep:continue
                    div=[d for d in pp if d<=isqrt(2*n) and ((d!=p and p%d==0) or (d!=q and q%d==0))]
                    total+=1-(1 if any(d<=31 for d in div) else len(div))
        supports.append(S&pp);margins.append(total-(a*(-ml)+C)//b-1)
    mixed=set();centers=set()
    for x in range(2,n-17):
        A,B=halves(x)
        for U,V in [(A,B),(B,A)]:
            f=frozenset([U[1],U[3],V[1],V[2],V[3]])
            if f<=pp:mixed.add(f)
    for p in pp:
        for h in (0,6,12):
            q=2*n-h-p;f=frozenset((p,p+6,q,q+6))
            if p+6<=q and f<=pp:centers.add(f)
    for name,sets in [('mixed',mixed),('six',centers)]:
        inner=[z for z in sets if any(z<=s for s in supports)]
        print(n,name,'distinct',len(sets),'inside',len(inner),'outside',len(sets)-len(inner),'first inside',min((sorted(z) for z in inner),default=[]))
    print(n,'best',max(margins),'sum',sum(margins),'passing',sum(m>=0 for m in margins))
if __name__=='__main__':
    for n in (1486,13204):audit(n)
