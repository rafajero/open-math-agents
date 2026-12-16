"""Regenerate small exact-threshold tests and arithmetic profiles. Python 3.11+."""
import io,csv,sys
from pathlib import Path
from collections import Counter
from itertools import combinations
buf=io.StringIO(newline='')
writer=csv.writer(buf,lineterminator='\n')
writer.writerow(('perfil','grupo','c','b','i','j','via','testemunha'))
counts=Counter()
def put(cls,c,b,i,j,mode,data):
 counts[cls,mode]+=1
 writer.writerow((f'{cls}-{c}-{b}-{i}-{j}',cls,c,b,i,j,mode,data))
def example(c,b,odd):
 # Reverse orientation, k=c+3+b, D=k-4. Six outside sources for the
 # even block. In the odd example all inside points send to one sink.
 D=b+c-1
 N=2*D+6
 n=2*D-int(odd)
 U=set(range(n));V=set(range(N));M=2*D+1 if not odd else 2*D-1
 def arc(i,j):
  if i in U and j in U:return 0<(j-i)%M<=M//2
  if i in U:return odd and j==n
  if j in U:return not odd or i!=n
  return i>j
 A={i:{j for j in V if arc(i,j)} for i in V}
 assert all((i in A[j])!=(j in A[i]) for i,j in combinations(V,2))
 I={i:{j for j in V if i in A[j]} for i in V}
 X={x for x in U if len(A[x])==D}
 assert all(len(A[x])<=D and len(I[x]&U)+len(A[x])>=2*D-1 and len(I[x])+len(A[x])==2*D+5 for x in U)
 loss=sum(2*(D-len(A[x]))+len(A[x]-U) for x in U)
 assert loss==len(U) and 2*len(X)>=len(U)
 # Every subset has a low vertex iff the greedy deletion ends empty.
 T=set(X)
 while T:
  x=min(T,key=lambda v:len(I[v]&T))
  assert len(I[x]&T)<max(c+1,b+2)
  T.remove(x)
 assert any(len(I[x]&(U-X))>=min(b-2,c-3) for x in X)
 assert (len(U)>=2*D)==(not odd)
 if odd:
  assert b==2 and len(X)==len(U)
  B=I[0]&U
  y=next(a for a in B if I[a]&B)
  P=(B-{y})|{0}
  assert len(P)==c and all(not P<=A[z] for z in U-P)
 else:assert len(X)==D
 for i in range(1,7):
  for j in range(1,b):
   # p0,...,pc, then the two parents, then j and b-j private leaves.
   f=list(range(c+1))+[N-1,N-2]+list(range(c+1,c+1+b))
   E=[(h,h+1) for h in range(c)]+[(c+1,i),(c+2,7)]+[(c+1+(h>=j),c+3+h) for h in range(b)]
   assert len(f)==len(set(f))==c+3+b and len(E)==len(f)-1
   assert all(f[v] in A[f[u]] for u,v in E)
   put('impar' if odd else 'par',c,b,i,j,'copia',' '.join(map(str,f)))
for c in range(7,19):
 for b in range(2,10):example(c,b,False)
 example(c,2,True)
# Separate checks of the bounds for t tips and surplus s.
for t in range(1,11):
 for b in range(t,t+9):
  for s in range(10):
   base=6 if t==2 else 3*t//2+2
   j=base+s
   c=j+4
   D=c+b-1
   k=c+t+b+1
   E=D+(t-1)//2
   assert 2*k-2+s-E-j==D+int(t!=2)
   assert j-1<=2*b+2+s
   assert c-1+(c+2*(t+b)+s)<=2*k-3+s
   put('janela',c,b,t,s,'limite',j)
data=buf.getvalue().encode()
if len(sys.argv)==2:Path(sys.argv[1]).write_bytes(data)
else:assert Path(__file__).with_name('sample_BR.csv').read_bytes()==data
print(dict(counts),sum(counts.values()))
