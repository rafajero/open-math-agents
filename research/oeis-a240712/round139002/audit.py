"""Validate the 40,000 stored comparisons, including 3343 previously unresolved rows."""
import csv
from pathlib import Path
D=Path(__file__).parent
def read(name):return list(csv.DictReader((D/(name+'.csv')).open()))
for name,start in [('history',96551),('fresh',116551)]:
 rows=read(name);assert [int(r['n']) for r in rows]==list(range(start,start+20000))
 for r in rows:
  a={k:int(v) for k,v in r.items()}
  assert a['J37']<=a['J']<=min(a['J6'],a['J12']) and a['cost']<=a['budget']
  assert a['B13']<=a['F13'] and a['B23']<=a['F23']
for z in (13,23):
 rows=read('centers'+str(z));pairs=read('pairs'+str(z))
 accepted={(int(r['a']),int(r['b'])) for r in pairs if r['accepted']=='1'}
 for r in rows:
  fs=list(map(int,r['factors'].split()));p=int(r['p']);assert all(p%f==0 and f*f<=p for f in fs)
  credits=sum(a in fs and b in fs for a,b in accepted)
  assert credits<=max(0,len(fs)-1)
