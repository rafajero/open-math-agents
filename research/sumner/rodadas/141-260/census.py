"""R141–260: fifteen exterior counts, eight component strata, three sinks."""
import sys
from pathlib import Path
from itertools import combinations_with_replacement
from collections import Counter
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/'111-140'))
from pools140 import partitions,costs,classify_profile
print('round\tt\tcomponents\tprofiles\tzero\tanchor\tshift\taverage\topen')
for t in range(11,26):
 for group in range(2,10):
  counts=Counter()
  for n in range(10,18):
   m=n-7
   N=2*m+5
   if t>N:continue
   for q in range(2,m+1):
    if min(q,9)!=group:continue
    for sizes in partitions(m,q):
     # Two surplus incidences; depositing either in the dummy bin permits fewer.
     profiles=set()
     for a,b in combinations_with_replacement(range(q+1),2):
      profiles.add(tuple(sorted((s,1+int(i==a)+int(i==b)) for i,s in enumerate(sizes))))
     for profile in profiles:
      w=[max(1,2*s-2) for s,_ in profile]
      W=sum(w)
      for c in costs(t):
       result=classify_profile(profile,t,c)
       if result=='open':
        # Union bound over all seven cyclic shifts, valid also for triple ports.
        loss=sum(v*sum(h*min(7,k*l) for k,h in enumerate(c,1)) for v,(_,l) in zip(w,profile))
        low=N-t+1
        if low>W or loss<7*min(low*(N+1-low),W*(N+1-W)):result='average'
       counts[result]+=1
  print(141+(t-11)*8+group-2,t,group if group<9 else '9+',sum(counts.values()),*[counts[k] for k in ('zero','anchor','shift','average','open')],sep='\t')
