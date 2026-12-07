from six import *
from screen import bound
from certificates import branches
def tree(arcs,k):return list(map(tuple,arcs))+[(t//2,5+j) if t%2 else (5+j,t//2) for j,t in enumerate(k)]
def main():
 out=open(p/'refined.jsonl','w');V=list(range(11));counts=Counter()
 for arcs,k,cover,bad,kind,cert in map(json.loads,open(p/'cases.jsonl')):
  if kind!='residual':continue
  E=tree(arcs,k);centers=[];covered=set()
  for x in V:
   l,r=map(bound,branches(x,V,E))
   ds=set(range(max(5,r),min(15,20-l)))
   if ds-covered:centers.append([x,l,r]);covered|=ds
  bad=tuple(sorted(set(range(5,15))-covered));mode='new-pivot' if not ({5,14}&set(bad)) or forced(bad) else 'remaining'
  if mode=='remaining':
   h=bound(forest(V,E));mode='whole' if h<=20 else mode
  else:h=None
  print(json.dumps([arcs,k,bad,mode,centers,h],separators=(',',':')),file=out);counts[mode]+=1
 print(counts)
if __name__=='__main__':main()
