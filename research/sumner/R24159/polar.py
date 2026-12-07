from refine import *
from search import components
def lowhigh(E):
 V=set(range(11))
 for x,y in sorted(E):
  S=[set() for _ in range(4)]
  for C in components(V-{x,y},{e for e in E if not {x,y}.intersection(e)}):
   j=next(2*int(z==y)+int(a==z) for a,b in E for z in (x,y) if z in (a,b) and C.intersection((a,b)));S[j]|=C
  F=[forest(s,[e for e in E if set(e)<=s]) for s in S];hs=list(map(bound,F))
  for perm in itertools.permutations(range(4)):
   used=0
   for j in perm:
    if S[j] and used+hs[j]>(14,4,4,14)[j]:break
    used+=len(S[j])
   else:return x,y,F,perm
if __name__=='__main__':
 a=[lowhigh(set(tree(e,k))) for e,k,_,_,m,_ in map(json.loads,open(p/'cases.jsonl')) if m=='pair'];print(len(a),sum(x is None for x in a))
