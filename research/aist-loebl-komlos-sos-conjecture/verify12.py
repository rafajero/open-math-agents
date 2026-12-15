"""LKS-12. Medians with a sparse boundary and many high vertices.
Labelled family, with a formula for each block. Checks all edges in the injection.
"""
import json
def witness(r,ell):
    k=20*r
    h=k-r+1
    m=h-1
    slack=m-(r+1)
    # X = clique order h. Each x in X sees r distinct degree-two relays.
    # Relay p sees x=floor(p/r) and high vertex p%slack in block p//slack.
    # Each outer block has a clique of order m joined to r+1 independent vertices.
    nb=(r*h+slack-1)//slack
    high=h+nb*m
    low=r*h+nb*(r+1)
    n=high+low
    assert k>=20*r and r>ell>=2 and m<k and m-1+(r+1)==k
    assert h-1+r==k and high>=low and n>=4*h
    assert (nb-1)*slack < r*h <= nb*slack and slack>r
    # Distinct representatives prove |Y| <= |N_H(Y)| for ALL low subsets.
    # Low neighbors of the cliques use the last r+1 high vertices of their block.
    # Relays use a disjoint initial interval of each block. No direct long shortcut.
    def adj(x,y):
        (a,i),(b,j)=sorted([x,y])
        if a==b==0: return i!=j
        if a==0: return b==1 and j//r==i
        if a==1: return b==2+2*(i//slack) and j==i%slack
        return a%2==0 and ((a==b and i!=j) or b==a+1)
    def legal(x):
        a,i=x
        return 0<=a<2+2*nb and 0<=i<([h,r*h][a] if a<2 else m if a%2==0 else r+1)
    # Build a spider with long enough arms and need a=r-ell positions outside X.
    lengths=[k//ell+(i<k%ell) for i in range(ell)]
    deficit=r-ell
    take=[0]*ell
    for j in range(deficit): take[j%ell]+=1
    assert all(b<=l-3 for b,l in zip(take,lengths))
    f=[(0,0)]
    used=set(f)
    start=1
    for i,(l,b) in enumerate(zip(lengths,take)):
        old=(0,0)
        for step in range(l):
            if step<l-b-1:
                x=(0,start)
                start+=1
            elif step==l-b-1:
                x=(1,old[1]*r)
            elif step==l-b:
                x=(2+2*(old[1]//slack),old[1]%slack)
            else:
                # Reserve the entrance vertices of all later branches.
                x=next((old[0],j) for j in range(slack,m) if (old[0],j) not in used)
            assert legal(x) and x not in used and adj(old,x)
            f.append(x)
            used.add(x)
            old=x
    assert start==h and len(f)==len(used)==k+1
    return dict(q=3,k=k,n=n,graph=f'X + {r*h} relays + {nb} blocks of order {k+1}, r={r}',
                tree='spider '+str(lengths),copy=json.dumps(f),
                label='median and expansion by representatives, entire copy checked',
                high=high,low=low,branches=take,positions=deficit,leaves=ell)
def examples():
    for r in (3,4,5,6,7,8,10,12,16,20,25,40,60,100,200):
        for ell in sorted({2,3,4,5,r//2,r-2,r-1}):
            if 2<=ell<r: yield witness(r,ell)
if __name__=='__main__':
    cases=list(examples())
    print(len(cases),'trees,',len(set(x['graph'] for x in cases)),'hosts, largest k and n',
          max(x['k'] for x in cases),max(x['n'] for x in cases))
