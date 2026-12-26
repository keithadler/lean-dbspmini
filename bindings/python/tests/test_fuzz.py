"""Damaged input is refused or read as something else valid. It never crashes the process."""

import random
import unittest

from dbspmini import Error, Live, col, table
from dbspmini._engine import _runs

t = table("t", k=str, v=int)
u = table("u", k=str, w=int)


class Fuzz(unittest.TestCase):
    def test_changes(self):
        rng, live, seen = random.Random(1), t.start(), set()
        good = b"".join(_runs(t, [("ab", 1), ("é", 2**70), ("", -1)], 1))
        for _ in range(20_000):
            b = bytearray(good)
            for _ in range(rng.randint(1, 4)):
                at = rng.randrange(len(b) + 1)
                action = rng.random()
                if action < 0.6 and at < len(b):
                    b[at] = rng.choice([0, 1, 2, 3, 255, rng.randrange(256)])
                elif action < 0.8:
                    del b[at:]
                else:
                    b[at:at] = rng.randbytes(rng.randint(1, 9))
            before = live.rows() if rng.random() < 0.01 else None
            try:
                live._push(bytes(b))
                seen.add("read")
            except Error:
                seen.add("refused")
                if before is not None:
                    self.assertEqual(live.rows(), before)
        self.assertEqual(seen, {"read", "refused"})

    def test_queries(self):
        rng, seen = random.Random(2), set()
        good = t.join(u, on="k").where((col("v") > 1) & ~(col("w") == 2)).group_by("k").sum("v")
        words = good.union(t.distinct()).text.replace("(", " ( ").replace(")", " ) ").split()
        for _ in range(8_000):
            x = list(words)
            for _ in range(rng.randint(1, 2)):
                i, j, action = rng.randrange(len(x)), rng.randrange(len(x)), rng.random()
                if action < 0.4:
                    x[i] = rng.choice(words + ['"', "\\", '""', "9" * 30, "-", "é"])
                elif action < 0.6:
                    del x[i]
                elif action < 0.8:
                    x.insert(i, rng.choice(words))
                else:
                    x[i], x[j] = x[j], x[i]
            try:
                with Live(" ".join(x)) as live:
                    seen.add("read")
                    live.push(insert={"t": [("a", 3)], "u": [("a", 4)]})
            except Error:
                seen.add("refused")
        self.assertEqual(seen, {"read", "refused"})


if __name__ == "__main__":
    unittest.main()
