import itertools,json
# all nonmixed component size partitions, full degree arithmetic
def parts(n,M=11):
 if n==0:yield ();return
 for m in range(min(n,M),0,-1):
  for t in parts(n-m,m):yield (m,)+t
def options(n):
 for S,R in itertools.product(parts(5),parts(n-5)):
  ds=[(m,n+2*m-13,3) for m in S]+[(m,n+2*m-11,4) for m in R]
  if not all(0<=d<=l for m,d,l in ds):continue
  q=sum(m*d for m,d,l in ds)
  if q%4:continue
  b=q//4
  if (4*n-5-4*b)%3:continue
  a=(4*n-5-4*b)//3
  if not all(d<=b and l-d<=a for m,d,l in ds):continue
  yield S,R,a,b
out={}
for n in range(6,12):
 out[n]=list(options(n))
 for S,R,a,b in out[n]:
  if n==10:
   assert 3 in S and max(R)<3
  else:
   assert n==11 and max(S+R)<=2
   p=S.count(2)
   assert 15-2*p>a+b or (15-2*p==a+b and 2*p<b)
print(out)
json.dump(out,open('absence.json','w'))
