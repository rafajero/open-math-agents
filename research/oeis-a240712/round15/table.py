"""List the 27 diagonal tests surviving each small-prime wheel by target residue."""
import csv
from math import gcd
from pathlib import Path
def rows(n,mod):
    return [(g,r,s) for g in (3,6) for r in range(g) for s in (0,g,2*g)
            if all(gcd(n-r-s+v,mod)==1 for v in (0,2*g,2*r,2*g+2*r))]
def main():
    out=Path(__file__).with_name('diagonal.csv')
    with out.open('w',newline='') as f:
        w=csv.writer(f);w.writerow(('residue_mod_2310','viable_of_27'))
        w.writerows((a,len(rows(a,2310))) for a in range(2310))
    for mod in (210,330,2310):
        blocked=[a for a in range(mod) if not rows(a,mod)]
        print(mod,len(blocked))
    assert not rows(0,330)
    assert sum(not rows(a,2310) for a in range(2310))==1007
if __name__=='__main__':main()
