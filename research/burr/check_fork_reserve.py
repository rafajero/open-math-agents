"""Burr L13-Z. Run with the planning snapshot of Burr.sqlite (triagem_l134).
Usage: python3 check_fork_reserve.py Burr.sqlite [results.jsonl]
Each input key has already been normalized to an occupied path source.
The flags are arithmetic checks, not Lean proofs for individual rows.
"""
from collections import Counter
import json
import sqlite3
import sys
from pathlib import Path


def price(r, a, i, sharpen=True):
    if i == r+a+1:
        cost = 2*a+1-r
    elif i < r:
        b = max(0, i-1)
        u = min(b, a-1)
        cap = min(a, r-i) if sharpen else a
        cost = max(b+u+2, 2*u+cap+2)-r
    else:
        e = int(i != r)
        cost = max(r+a+2*e-i-4, r+4*a+2*e-2*i-3)
    return max(0, (cost+1)//2)


def fits(r, a, p, sharpen=True):
    costs = sorted(price(r, a, i, sharpen) for i in p)
    return all(v <= j for j, v in enumerate(costs))


def scan(path):
    db = sqlite3.connect(Path(path).resolve().as_uri()+'?mode=ro', uri=True)
    for key, front in db.execute(
        "SELECT DISTINCT perfil,substr(plano_id,-2) FROM triagem_l134 "
        "WHERE criterio IS NULL ORDER BY perfil"):
        r, a, p = json.loads(key)
        c = r+a+1
        q = p.copy()
        q.remove(c-1)
        q = [i+int(i == c) for i in q]
        assert c+len(p) == c+1+len(q)
        yield dict(id='P02.1.4-L13-Z/'+key, front=front, a=a, r=r,
                   direct=fits(r,a,p), extended=fits(r,a+1,q),
                   old_direct=fits(r,a,p,False), old_extended=fits(r,a+1,q,False))
    db.close()


if __name__ == '__main__':
    rows = list(scan(sys.argv[1]))
    assert len(rows) == len({x['id'] for x in rows}) == 951
    wins = Counter((x['front'],x['a']) for x in rows if x['direct'] or x['extended'])
    assert wins == {('F1',4):120, ('F1',5):79, ('F1',6):2}
    print(wins)
    if len(sys.argv)>2:
        Path(sys.argv[2]).write_text(''.join(json.dumps(x)+'\n' for x in rows))
