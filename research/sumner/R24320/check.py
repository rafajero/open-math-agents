"""Arithmetic boundaries and a local obstruction to using two independent hits."""
import csv,sys
w=csv.writer(sys.stdout)
w.writerow(['family','k','values'])
for k in range(5,261):
    i=(k+13)//3
    bound=2**(i-1)*(k+16-3*i)+k-13
    assert bound==max(2**(j-1)*(k+16-3*j)+k-13 for j in range(3,i+1))
    def possible(n):
        size=n-3
        for j in range(1,i):
            size=(size+k+max(0,2*j-5)-4)//2
            if size+j+1<2*k+3:return False
        return True
    assert not possible(bound-1) and possible(bound)
    w.writerow(['bound',k,i,bound,3*k+11,1])
for k in range(5,37):
    Z=set(range(2*k+2))
    x,y=len(Z),len(Z)+1
    T=set(range(y+1,y+1+4*k+10))
    V=Z|{x,y}|T
    O={a:set() for a in V}
    for a in V:
        for b in range(a+1,len(V)):
            if a in Z and b in Z:win=b-a<=len(Z)//2
            elif a in Z:win=a!=(1 if b==y else (0 if b==x else b%2))
            elif a==x:win=b==y or b in [y+1,y+2]
            elif a==y:win=b<=y+3
            else:win=b-a<=len(T)//2
            u,v=(a,b) if win else (b,a)
            O[u].add(v)
    assert all((v in O[u])!=(u in O[v]) for u in V for v in V if u!=v)
    Q={q for q in Z if len(O[q]&Z)>=k}
    assert all(O[u]&Q for u in V-Z) and not O[x]&O[y]&Q
    assert len(V)%2==0 and min(min(len(o),len(V)-1-len(o)) for o in O.values())==4
    assert all(len(o)==4 or len(o)>=2*k+4 for o in O.values())
    w.writerow(['pair',k,len(V),len(Q),len(O[x]&O[y]&Q),0])
