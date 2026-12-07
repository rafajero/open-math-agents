from math import isqrt
from functools import cache
from pathlib import Path
import csv
@cache
def prime(n):return n>1 and all(n%i for i in range(2,isqrt(n)+1))
with (Path(__file__).parent/'homogeneous.csv').open('w') as f:
 w=csv.writer(f);w.writerow(('n','a','p','a+6','p-6'))
 for n in range(156551,176551):
  for a in range(3,n-5,2):
   p=2*n-a
   if all(prime(t) for t in (a,p,a+6,p-6)):
    w.writerow((n,a,p,a+6,p-6));break
  else:raise ArithmeticError(n)
