"""Verify the three triggered cases independently by trial division."""
import csv
from functools import cache
from math import isqrt
from pathlib import Path
d=Path(__file__).parent
@cache
def prime(x):
    return x>=2 and all(x%f for f in range(2,isqrt(x)+1))
def capacity(vertices):
    picked=set()
    for b in sorted(vertices):
        if b-12 not in picked: picked.add(b)
    return len(picked)
checks=list(csv.DictReader((d/'checks.csv').open()))
witness=[]
for n,K,C23,C37 in [(39310,231,235,215),(43531,196,197,183),(46279,205,207,190)]:
    q=[b for b in range((n+1)//2,3*n//2+1) if prime(b) and (prime(b-12) or prime(b+12))]
    assert sum(prime(2*n-b) for b in q)==K
    live={b for b in q if not (prime(2*n-b-6) or prime(2*n-b+6)) and all((2*n-b)%p for p in (2,3,5,7,11,13,17,19,23))}
    assert capacity(live)==C23
    first=None
    for r in checks:
        if int(r['n'])!=n: continue
        b,y,f=map(int,(r['vertex'],r['composite'],r['factor']))
        assert y==2*n-b and f<y and y%f==0
        live.remove(b)
        assert capacity(live)==int(r['capacity'])
        if first is None:
            witness.append((n,b,f))
            if capacity(live)<K:first=f
    assert capacity(live)==C37
    print(n,first)
s='import Std\nnamespace A240712.Round49002\ndef witnesses : List (Nat × Nat × Nat) := ['+', '.join(str(w) for w in witness)+']\ntheorem proper_factors : witnesses.all (fun (n,b,f) => decide (1 < f ∧ f < 2*n-b ∧ (2*n-b)%f=0)) = true := by decide\n#print axioms proper_factors\nend A240712.Round49002\n'
(d/'Factors.lean').write_text(s)
