"""Finite diagnostics for Burr L13-R. Run without -O. No external packages."""
from collections import Counter

# Search the sufficient criterion Bridge.Bounds in the range r>=3.
# For fixed j maximize lo, take the largest justified P,Q and the smallest p.
def fee(h):return max(0,h-2)//2
def room(r,a,d):return r<=1 or (a>=2 and 2*(r//2)<=a+1) or d+r//2<=a
def clear(r,a,l,t,k,u):
 h=u-1
 j=0 if fee(h)==0 else l+t+fee(h)-1
 return 1<=u<=k-2 and k<=r+2*a+2*l and (u==1 or (h<=r and (not fee(h) or l+t+fee(h)<=a) and h+a+j<k and h+j<r+2*l))
def cost(r,k,u):return k-1-u+r+k-2+max(0,2-u)
def details(r,a,l,t):
 d=l+t;b=(r+1)//2;L=max(0,t+b-1-l)
 if not (r>=3 and l>=1 and t>=1 and room(r-2,a,d) and L<=a):return
 Q=a+l+t-b
 mv=[]
 for j in range(L+1):
  k=r+j
  u=next(i for i in range(k-2,0,-1) if clear(r,a,l,t,k,i))
  P=r+a+d-(cost(r,k,u)+1)//2
  p=max(0,a+l-P)
  if not j:
   if not(2*d<=P and (max(0,a-2*d-2)+l+2*t-1<=Q or (l+2*t-1<=Q and a+2*l+3*t<=P+Q+1)) and a+l+2*t<=P+Q and a+2*l+2*t<=P+Q+1):return
   init=(u,P,Q)
  if not(l+p<=a and j+(l+p-1)<=a+2*d):return
  mv.append((u,p))
 return init,mv

def windows():
    # Full enumeration of both sets on [0,8). q is the identity.
    for a,N,l,t in [(3,3,1,1),(4,4,1,1),(4,4,1,2),(4,4,2,1)]:
        W=[((1<<a)-1)<<i for i in range(N+1)]
        for x in range(1,256,2):
            P=x.bit_count()
            if P<2*(l+t):continue
            for y in range(256):
                Q=y.bit_count()
                if (y&~W[0]).bit_count()<t:continue
                if not (max(0,2*a-N-2)+l+2*t-1<=Q or
                        (l+2*t-1<=Q and a+2*l+3*t<=P+Q+1)):continue
                if P+Q<a+l+2*t or P+Q+1<a+2*l+2*t:continue
                for b,w in enumerate(W):
                    if not (x>>b)&1:continue
                    X,Y=x&~w,y&~w
                    if X.bit_count()>=l and Y.bit_count()>=t and (X|Y).bit_count()>=l+t:
                        yield 'windows',(a,N,l,t,x,y),b
                        break
                else:raise AssertionError((a,N,l,t,x,y))

def obstruction():
    # c=4, d=1, k=6. The fixed tip 4 has eight exits, all to sinks.
    C=range(13,23)
    Z=range(5,13)
    path=range(4)
    A={(3,2),(2,1),(1,0),(3,4)}|{(4,v) for v in Z}
    A|={(v,u) for v in C for u in C if u<v}
    A|={(v,u) for v in C for u in [*path,*Z]}
    assert all((y,x) not in A for x,y in A)
    out=lambda v:{u for x,u in A if x==v}
    inc=lambda v:{u for u,y in A if y==v}
    assert min(len(out(v)|inc(v)) for v in range(23))>=9
    assert all(inc(v)-set(range(5)) for v in path)
    assert inc(4)=={3} and len(out(4))==8 and not any(out(u) for u in out(4))
    assert all((max(v,u),min(v,u)) in A for u in C for v in C if u!=v)
    return sorted(A)

def cases():
    assert details(14,10,1,2)
    yield 'witness',(14,10,1,2),details(14,10,1,2)
    for r in range(3,43):
        span=(3*r+1)//2-2
        for a in range(1,2*r-1):
            for l in range(1,4):
                for t in range(1,5):
                    v=details(r,a,l,t)
                    if a>=span and 2*l<r and 2*t+2<r:assert v
                    yield 'profile',(r,a,l,t),(a>=span,v)
        for l in range(1,r+1):
            for t in (1,2,max(3,(r+1)//2),r+1,2*r,10**6):
                if 2*l<r and r<=2*t+2:
                    assert 3*((r+1)//2)-3<=span and l+r-1<=span
                if 2*l>=r+1:assert room(r-2,span,l+t)
                yield 'budget',(r,l,t),(span,2*r-2)
    for c in range(3,12):
        for d in range(1,14):
            for inside in range(1,c+1):
                for free in range(d):
                    deg=2*(c+1+d)-3-inside-free
                    assert deg>(c-1)+d
                    yield 'turn',(c,d,inside,free),deg-(c-1)-d
    yield from windows()
    yield 'limit',(3,0,1),obstruction()

if __name__=='__main__':
    counts=Counter(k for k,x,y in cases())
    print(counts,sum(counts.values()))
    print('Witness',details(14,10,1,2))
