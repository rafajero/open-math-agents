"""Rebuild a separate staging database with node check.js > tests.csv && python3 history.py."""
from pathlib import Path
import sqlite3, csv, json
p = Path(__file__).resolve().parent
db = sqlite3.connect(p/"R24309.sqlite")
with db:
    db.execute("CREATE TABLE IF NOT EXISTS batch(id TEXT PRIMARY KEY, data TEXT, argument TEXT)")
    db.execute("CREATE TABLE IF NOT EXISTS tests(batch TEXT,kind TEXT,id TEXT,pass INTEGER,params TEXT,PRIMARY KEY(batch,kind,id))")
    db.execute("CREATE TABLE IF NOT EXISTS items(id TEXT PRIMARY KEY,batch TEXT,type TEXT,rel TEXT,detail TEXT)")
    with (p/"batch.csv").open(encoding="utf8") as f:
        row = next(csv.DictReader(f))
    db.execute("INSERT OR REPLACE INTO batch VALUES(?,?,?)",("R24309",json.dumps(row,ensure_ascii=False),(p/"README.md").read_text(encoding="utf8")))
    fields = {
        "K":"bad common", "budget":"m a minLoss limit optimalH fixedLoss",
        "arms":"b f H0 m a", "side":"N m a minLoss limit optimalH",
        "reserve":"N k u Z required eligible"
    }
    def tests():
        with (p/"tests.csv").open(encoding="utf8") as f:
            reader=csv.reader(f)
            next(reader)
            for kind,key,ok,*params in reader:
                assert len(fields[kind].split())==len(params)
                yield "R24309",kind,key,int(ok),json.dumps(dict(zip(fields[kind].split(),map(int,params))))
    db.executemany("INSERT OR REPLACE INTO tests VALUES(?,?,?,?,?)", tests())
    notes=[
        ("share","dead end","IH","Three private cyclic vertices and a shared source force use of that source by a two-leaf out-star. Reopen only with image control."),
        ("criterion","written","R4.H2","Use common predecessors in K, reserve laterals and delay o. See (1)."),
        ("two","written","criterion","Two-arm source centroid, larger branch has outgoing edge at z, n >= 62."),
        ("side","written","criterion","Positive lateral mass s, centroid, two outgoing branches, N >= 256s and b+f <= 3N/4."),
        ("plan","high","criterion","Three comparable branches and mixed centroid. Change priority if a multi-root reserve becomes available."),
        ("lean","pending","criterion","Frontier.lean uncompiled, executor HTTP 502. No axioms audited. No Left to Solve publication.")
    ]
    db.executemany("INSERT OR REPLACE INTO items VALUES(?,?,?,?,?)",(("R24309."+k,"R24309",t,r,d) for k,t,r,d in notes))
    result=db.execute("SELECT count(*),sum(pass) FROM tests WHERE batch='R24309'").fetchone()
    assert result==(int(row["tests"]),int(row["pass"])),result
    assert db.execute("PRAGMA integrity_check").fetchall()==[("ok",)]
print(result)
db.close()
