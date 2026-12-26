"""The same questions asked to SQLite, which shares no code or authors with this library."""

import random
import sqlite3
import unittest
from collections import Counter

from dbspmini import col, table

a = table("a", k=int, s=str, v=int)
b = table("b", k=int, w=int)
e = table("e", {"from": int, "to": int})
r = table("r", tag=int, node=int)
total = a.group_by("k").sum("v", "total")

QUERIES = [
    (a, "SELECT * FROM a"),
    (a.where((col("v") > 0) & ~(col("s") == "x") | (col("k") <= 1)),
     "SELECT * FROM a WHERE v > 0 AND NOT s = 'x' OR k <= 1"),
    (a.select("s", d=col("v") * 2 - col("k")), "SELECT s, v * 2 - k FROM a"),
    (a.select("s").distinct(), "SELECT DISTINCT s FROM a"),
    (a.select("k").union(b.select("k")), "SELECT k FROM a UNION ALL SELECT k FROM b"),
    (a.join(b, on="k"), "SELECT a.k, s, v, w FROM a JOIN b ON a.k = b.k"),
    (a.join(b, on={"k": "k", "v": "w"}), "SELECT a.k, s, v FROM a JOIN b ON a.k = b.k AND v = w"),
    (a.group_by("k", "s").count("n"), "SELECT k, s, count(*) FROM a GROUP BY k, s"),
    (total, "SELECT k, sum(v) FROM a GROUP BY k"),
    (a.group_by("s").min("v"), "SELECT s, min(v) FROM a GROUP BY s"),
    (a.group_by("s").max(col("v") * col("v")), "SELECT s, max(v * v) FROM a GROUP BY s"),
    (a.join(b, on="k").group_by("s").sum("w"), "SELECT s, sum(w) FROM a JOIN b ON a.k = b.k GROUP BY s"),
    (total.where(col("total") > 2).join(b, on="k").group_by("w").max("total"),
     "SELECT w, max(t) FROM (SELECT k, sum(v) t FROM a GROUP BY k HAVING t > 2) x "
     "JOIN b ON x.k = b.k GROUP BY w"),
    (r.reach(e), 'WITH RECURSIVE x AS (SELECT tag, node FROM r UNION '
                 'SELECT tag, "to" FROM x JOIN e ON node = "from") SELECT * FROM x'),
    (e.closure(), 'WITH RECURSIVE x AS (SELECT "from" p, "to" q FROM e UNION '
                  'SELECT p, "to" FROM x JOIN e ON q = "from") SELECT * FROM x'),
]


class SQLite(unittest.TestCase):
    def test_same_answers(self):
        for seed in range(4):
            rng = random.Random(seed)
            db = sqlite3.connect(":memory:")
            self.addCleanup(db.close)
            db.executescript('CREATE TABLE a (k, s, v); CREATE TABLE b (k, w);'
                             'CREATE TABLE e ("from", "to"); CREATE TABLE r (tag, node);')
            make = {
                a: lambda: (rng.randint(0, 4), rng.choice(["x", "é", ""]), rng.randint(-3, 3)),
                b: lambda: (rng.randint(0, 4), rng.randint(-2, 2)),
                e: lambda: (rng.randint(0, 6), rng.randint(0, 6)),
                r: lambda: (rng.randint(0, 1), rng.randint(0, 6)),
            }
            names = {a: "a", b: "b", e: "e", r: "r"}
            held = {x: [] for x in make}
            live = [q.start() for q, _ in QUERIES]
            seen = [Counter() for _ in QUERIES]
            for step in range(250):
                changes = []
                for _ in range(rng.randint(1, 4)):
                    x = rng.choice(list(make))
                    marks = ",".join("?" * len(x.start().columns))
                    if held[x] and rng.random() < 0.48:
                        row = held[x].pop(rng.randrange(len(held[x])))
                        where = " AND ".join(f'"{c}" = ?' for c in x.start().columns)
                        db.execute(f"DELETE FROM {names[x]} WHERE rowid = "
                                   f"(SELECT rowid FROM {names[x]} WHERE {where} LIMIT 1)", row)
                        changes.append((x, row, -1))
                    else:
                        row = make[x]()
                        held[x].append(row)
                        db.execute(f"INSERT INTO {names[x]} VALUES ({marks})", row)
                        changes.append((x, row, 1))
                for i, (_, sql) in enumerate(QUERIES):
                    used = [c for c in changes if f"(table {names[c[0]]} " in QUERIES[i][0].text]
                    for row, n in live[i].push_counts(used):
                        seen[i][row] += n
                        if not seen[i][row]:
                            del seen[i][row]
                    want = Counter(db.execute(sql).fetchall())
                    self.assertEqual(live[i].rows(), want, (seed, step, sql))
                    self.assertEqual(seen[i], want, "the reported changes must add up to the result")


if __name__ == "__main__":
    unittest.main()
