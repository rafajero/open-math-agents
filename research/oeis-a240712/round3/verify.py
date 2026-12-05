"""Run next to round2/. Uses its exact ordered-witness sieve; all Miller-Rabin inputs below 2**64."""
from contextlib import redirect_stdout
from io import StringIO
from math import lcm
from pathlib import Path
from runpy import run_path
from sympy import isprime, primerange

with redirect_stdout(StringIO()):
    previous = run_path(str(Path(__file__).resolve().parents[1] / 'round2' / 'verify.py'))
centers = previous['ws'][6]
limit = previous['N']
missed = {m for m in range(5, limit+1) if centers[m] == 0}
doubles = sorted(m for m in missed if m+3 in missed)
triples = sorted(m for m in doubles if m+6 in missed)
print(len(missed), max(missed), doubles, triples)
assert (len(missed),max(missed),doubles,triples) == (42,5804,[5,6,7,16,31,76],[])

for R in (18,24,30,36,40,42):
    n = lcm(*range(1,R+1))
    assert 2*n+6 < 2**64
    for x in primerange(2,1_000_000):
        y = 2*n-6-x
        if x+6 <= y and all(isprime(v) for v in (x+6,y,y+6)):
            print(R,n,x,x+6,y,y+6)
            break
    else:
        raise AssertionError('No witness found within the trial range')
