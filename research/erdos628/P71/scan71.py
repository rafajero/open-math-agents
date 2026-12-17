"""Finite checks with fixed simultaneous selections, independent of the Lean proofs."""
from itertools import combinations,product
from pathlib import Path
import subprocess,sys,tempfile,json
root=Path(sys.argv[1] if len(sys.argv)>1 else '../P68')
sys.path.insert(0,str(root.absolute()))
from independent import cases
profiles=[]
def add(name,d,rows):
 vals=sorted(set().union(*(z for a,b,z in rows))); assert len(vals)<=128
 ids={x:i for i,x in enumerate(vals)}
 txt=f'{name} {len(rows)} {d}'
 for row in rows:
  for pts in row:txt+=' '+str(len(pts))+' '+' '.join(str(ids[x]) for x in sorted(pts))
 profiles.append(txt)
for name,build,args in cases:
 G,f,L,*_=build(*args)
 if len(L)<2:continue
 w=json.loads((root/(name+'.json')).read_text())
 B={tuple(t['T']):set(t['B'])-{0} for t in w['witnesses']}
 rows=[]
 for T in L:
  P=set.intersection(*(G[v] for v in T))-{0}
  assert P==B[tuple(T)]
  rows.append((P,P,P))
 assert all(set(a).isdisjoint(b) for a,b in combinations(L,2))
 add(name,3,rows)
# 13 disjoint triangle rows supported by the lines of PG(2,3).
pts=[x for x in product(range(3),repeat=3) if any(x) and next(a for a in x if a)==1]
lines=[{j for j,y in enumerate(pts) if sum(i*k for i,k in zip(x,y))%3==0} for x in pts]
assert len(pts)==13 and all(len(a&b)==1 for a,b in combinations(lines,2))
add('plane',3,[(v,v,v) for v in lines])
# Common edge and the minimum 7-point pool, as a set system.
vs=[set(t) for t in list(combinations(range(7),4))[:22]]
add('seven',1,[(v,v,v) for v in vs])
# The rank-eight example of P70. Use two fixed different shadows per Q.
from rank70 import build
for n in [23,45,89]:
 z=build(n);rows=[]
 for x,old,sh in z['rows']:
  o=set(old)-{z['anchor']}
  rows.append((o|{sh[0]},o|{sh[-1]},o|set(sh)))
 add('nojoin-'+str(n),1,rows)
with tempfile.TemporaryDirectory() as tmp:
 exe=tmp+'/check'
 subprocess.run(['c++','-std=c++17','-O3','subsets.cpp','-o',exe],check=True)
 r=subprocess.run([exe],input=str(len(profiles))+'\n'+'\n'.join(profiles),text=True,check=True,capture_output=True)
out=[];keys='sets cores size2plus largerD maxD equality small minGap minSurplus fullgap'.split()
for line in r.stdout.splitlines():
 name,*data=line.split();out.append(dict(name=name,**dict(zip(keys,map(int,data)))))
print(r.stdout);print({k:sum(z[k] for z in out) for k in keys[:4]})
Path('scan.json').write_text(json.dumps(out,indent=2))
