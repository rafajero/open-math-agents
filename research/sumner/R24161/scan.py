from pathlib import Path
import sys,re,json
from functools import lru_cache
from collections import Counter,defaultdict
p=Path(__file__).resolve().parent
for n in [54,56,59]:sys.path.insert(0,str(p.parent/f'R241{n}'))
from refine import branches,bound
from generate56 import records,rows,graphs,body,pat
from rows56 import mkcut,desc,raw
from verify import freeze,canonical,decode
from certificates import rule
ids={freeze(f):i for i,f,*_ in rows}
for n,file in [(59,'SixForests'),(60,'FourForests')]:
 s=(p.parent/f'R241{n}'/(file+'.lean')).read_text()
 for i,q,c,h in re.findall(r'theorem [BX](\d+) : Bound \(graph (\d+) (\d+)\) (\d+)',s):
  i,q,c,h=map(int,(i,q,c,h)); assert i==len(rows)
  V=set(range(q));E={(x,y) for x in V for y in V if c>>(11*x+y)&1};f=canonical(V,E);assert decode(f)==(V,E)
  ids[f]=i;graphs.append((V,E));rows.append((i,f,h,'',[],[]))
base=len(rows)
def reg(f):
 if f not in ids:
  h=bound(f);name,args,deps=rule(f,h);rs=[reg(x) for x in deps];i=len(rows);ids[f]=i;rows.append((i,f,h,name,args,rs));graphs.append(decode(f))
 return ids[f]
def census(n):
 for m,e,k,_ in records('pivots.jsonl'):
  if m==n:yield e,k
 if n==11:
  for e,k,*_ in map(json.loads,open(p.parent/'R24159/cases.jsonl')):yield e,k
def run(n):
 N=2*n-2;V=set(range(n));U=set(range(3,N-3));bands=[[3,N-4],list(range(n-1,N-3)),list(range(3,n-1)),list(range(6,N-4)),list(range(4,N-6))]
 @lru_cache(None)
 def hist(bad):
  @lru_cache(None)
  def dp(i,k,s,ext):
   if i==len(bad):return () if (k,s,ext)==(N,N*(N-1)//2,True) else None
   d=bad[i]
   for a in range(min(N-k,6 if d in (3,N-4) else N)+1):
    j=k+a;v=s+d*a
    if j and v<j*(j-1)//2+int(j<N):continue
    if v+(N-j)*d>N*(N-1)//2 or v+(N-j)*(N-4)<N*(N-1)//2:continue
    ans=dp(i+1,j,v,ext or bool(a and d in (3,N-4)))
    if ans is not None:return ((d,a),)+ans
   return None
  return dp(0,0,0,False)
 counts=Counter();short=Counter()
 with (p/f'rows{n}.jsonl').open('w') as out:
  for e,k in census(n):
   m=n-len(k);E=set(map(tuple,e))|{(t//2,m+j) if t%2 else (m+j,t//2) for j,t in enumerate(k)}
   fs=[branches(x,V,E) for x in range(n)];old=[tuple(rows[ids[f]][2] if f in ids and ids[f]<base else 100 for f in pair) for pair in fs]
   def uncovered(a):return tuple(sorted(d for d in U if not any(l+d<N and r<=d for l,r in a)))
   a=old;bad=uncovered(a);w=hist(bad);before=bad;state='old'
   mode=next((i for i,b in enumerate(bands) if not set(b)&set(bad)),None)
   if mode is None:
    for d in bad:
     for (l,r),pair in zip(a,fs):
      if max(l+d-N+1,r-d)==1:
       for f,h in zip(pair,(l+d-N+1,r-d)):
        if h==1:short[str(f)]+=1
    a=[tuple(map(bound,pair)) for pair in fs];bad=uncovered(a);mode=next((i for i,b in enumerate(bands) if not set(b)&set(bad)),None);state='refined' if mode is not None else 'open'
   cuts=[]; need=set(bands[mode]) if mode is not None else U-set(bad)
   while need:
    x=max(V,key=lambda x:sum(a[x][0]+d<N and a[x][1]<=d for d in need));l,r=map(reg,fs[x]);hit={d for d in need if rows[l][2]+d<N and rows[r][2]<=d};assert hit
    cuts.append((x,l,r));need-=hit
   print(json.dumps([e,k,raw((0,e,k)),state,before,w,mode,bad,hist(bad),cuts],separators=(',',':')),file=out)
   counts[len(k),state]+=1
 print(n,counts,'bounds',len(rows)-base,flush=True);(p/f'short{n}.json').write_text(json.dumps(short.most_common()))
if __name__=='__main__':run(int(sys.argv[1]))
