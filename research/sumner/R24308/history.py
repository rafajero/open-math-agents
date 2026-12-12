"""Rebuild a self-contained SQLite sidecar from the run. Never modify the master DB."""
from pathlib import Path
import sqlite3, subprocess, csv, io

root = Path(__file__).resolve().parent
text = subprocess.check_output(['node', 'check.js'], cwd=root, text=True)
rows = [tuple(map(int, r)) for r in list(csv.reader(io.StringIO(text)))[1:]]
assert len(rows) == 8352 and min(r[6] for r in rows) == 9
with open(root/'old144.csv') as f:
    old = [tuple(map(int, r)) for r in list(csv.reader(f))[1:]]
assert old == [r for r in rows if r[0] in (26,50,100)]
db = sqlite3.connect(root/'R24308.sqlite')
with db:
    db.execute("""CREATE TABLE IF NOT EXISTS profiles_r24308(
        q INTEGER,i INTEGER,j INTEGER,n INTEGER,loss INTEGER,available INTEGER,
        slack INTEGER,D INTEGER,t INTEGER,h INTEGER,uncovered INTEGER,
        PRIMARY KEY(q,i,j)) WITHOUT ROWID""")
    db.executemany('INSERT OR REPLACE INTO profiles_r24308 VALUES (?,?,?,?,?,?,?,?,?,?,?)', rows)
    db.execute('CREATE TABLE IF NOT EXISTS notes_r24308(source TEXT PRIMARY KEY, body TEXT)')
    for name in ['README.md','batch.csv','check.js','Cover.lean','Seats.lean','SparseJoin.lean']:
        db.execute('INSERT OR REPLACE INTO notes_r24308 VALUES (?,?)',(name,(root/name).read_text()))
    assert db.execute('SELECT count(*),sum(n-1),min(slack) FROM profiles_r24308').fetchone()==(8352,6102528,9)
assert db.execute('PRAGMA integrity_check').fetchall()==[('ok',)]
db.close()
