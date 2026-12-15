"""Small exact check for the interval bound. Enumeration of sets of emitters only."""
from itertools import combinations
def hits(E,N,g):
 return [y for y in range(min(E)-N+1,max(E)+1) if sum(y<=z<y+N for z in E)>=g]
def counts(M):
 for e in range(1,M+1):
  for N in range(1,M+1):
   for g in range(1,min(e,N)+1):
    k,r=divmod(e,g)
    cap=k*N-g+1+r
    periodic=[j//g*N+j%g for j in range(e)]
    assert len(hits(periodic,N,g))==cap
    peak=-1
    for other in combinations(range(1,M),e-1):
     E=(0,)+other
     z=len(hits(E,N,g))
     assert z<=cap
     peak=max(peak,z)
    yield N,g,e,cap,peak
if __name__=='__main__':
 x=list(counts(10))
 assert hits([1,2,4,5],3,2)==list(range(5))
 print('width cases',len(x),'periodic matches',sum(1 for v in x if v[-1]==v[-2]))
 print('failed stronger estimate', (3-2+1)*2, len(hits([1,2,4,5],3,2)))
