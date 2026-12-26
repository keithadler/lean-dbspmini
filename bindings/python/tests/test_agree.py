"""Replays the same random changes through C, Rust and Python and compares results.

Needs REPLAY_C and REPLAY_RUST to name the two replay programs; see bindings/test.sh."""

import os
import random
import subprocess
import tempfile
import unittest
from pathlib import Path

from dbspmini import col, table

t = table("t", k=str, a=int, f=bool)
e = table("e", {"from": int, "to": int})
e2 = table("e2", {"from": int, "to": int})
QUERIES = [
    t.where(col("f")).group_by("k").sum(col("a") * col("a")),
    t.group_by("k", "f").min("a").union(t.group_by("k", "f").max("a")),
    t.select("k", "a").join(e, on={"a": "from"}).minus(t.select("k", "a", b=col("a"))),
    t.select("k", "a").reach(e).group_by("k").count(),
    e.closure(),
    e.minus(e2),
]


def show(v):
    return f"b:{int(v)}" if isinstance(v, bool) else f"i:{v}" if isinstance(v, int) else f"s:{v}"


@unittest.skipUnless("REPLAY_C" in os.environ, "run through bindings/test.sh")
class Agree(unittest.TestCase):
    def test_agree(self):
        rng = random.Random(11)
        with tempfile.TemporaryDirectory() as d:
            query, changes = Path(d, "query"), Path(d, "changes")
            for q in QUERIES:
                for big in (False, True):
                    live, lines = q.start(), []
                    top = 2**63 - 1 if big else 5
                    for _ in range(150):
                        batch = []
                        for _ in range(rng.randrange(4)):
                            row = (rng.choice(["", "é", "x y"]), rng.randint(-top, top), rng.random() < .5)
                            batch.append(("t", row, rng.randint(-1, 2)))
                            batch.append(("e", (rng.randint(-5, 5), rng.randint(-5, 5)), rng.randint(-1, 2)))
                            batch.append(("e2", (rng.randint(-5, 5), rng.randint(-5, 5)), rng.randint(-1, 2)))
                        batch = [b for b in batch if b[0] in q._tables]
                        live.push_counts(batch)
                        lines += ["\t".join([n, str(w), *map(show, r)]) for n, r, w in batch] + ["push"]
                    query.write_text(q.text, "utf-8")
                    changes.write_text("\n".join(lines) + "\n", "utf-8")
                    want = sorted("\t".join([str(w), *map(show, r)]) for r, w in live.rows().items())
                    self.assertTrue(want)
                    for program in ("REPLAY_C", "REPLAY_RUST"):
                        got = subprocess.run([os.environ[program], query, changes], check=True,
                                             stdout=subprocess.PIPE).stdout.decode()
                        self.assertEqual(sorted(got.splitlines()), want, program)
