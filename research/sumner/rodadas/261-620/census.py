"""R261–620: fifteen exterior counts, eight component strata, three sinks."""
import sys
from pathlib import Path
from itertools import combinations_with_replacement
from collections import Counter
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/'111-140'))
from pools140 import partitions,costs,classify_profile
print('round\tt\tcomponents\tsurplus\tprofiles\tzero\tanchor\tshift\taverage\tcolors\topen')
for t in range(11,26):
 for group in range(2,10):
  strata=[Counter() for _ in range(3)]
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
       if result=='open' and sum(c[:2])>=5:
        d=t-(N-W)
        if 1<=d<=3:
         for assignment in combinations_with_replacement(range(q),d):
          if any(assignment.count(i)>w[i] for i in assignment):continue
          links=[profile[i][1] for i in assignment]
          if sum(links)+3-d<=5 or (d==3 and len(set(assignment))==2 and sum(profile[i][1] for i in set(assignment))<=4):
           result='colors';break
       strata[sum(l-1 for _,l in profile)][result]+=1
  for surplus,counts in enumerate(strata):
   print(261+((t-11)*8+group-2)*3+surplus,t,group if group<9 else '9+',surplus,sum(counts.values()),*[counts[k] for k in ('zero','anchor','shift','average','colors','open')],sep='\t')
