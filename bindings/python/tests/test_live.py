"""Behaviour of the Python package. Run from bindings/python: python3 -m unittest"""

import operator
import random
import threading
import unittest
from collections import Counter, defaultdict
from concurrent.futures import ThreadPoolExecutor, wait
from unittest.mock import patch

from dbspmini import _engine
from dbspmini import Error, Live, col, table

orders = table("orders", customer=int, amount=int)
customers = table("customers", customer=int, region=str)
edges = table("edges", {"from": int, "to": int})
starts = table("starts", tag=str, node=int)


class Basics(unittest.TestCase):
    def test_readme(self):
        live = (orders.join(customers, on="customer")
                .group_by("region").sum("amount", "revenue").start())
        self.assertEqual(live.columns, {"region": "str", "revenue": "int"})
        self.assertEqual(live.push(insert={orders: [(1, 25)], customers: [(1, "west")]}),
                         [(("west", 25), 1)])
        out = live.push(delete={orders: [(1, 25)]}, insert={orders: [(1, 40)]})
        self.assertEqual(dict(out), {("west", 25): -1, ("west", 40): 1})
        self.assertEqual(live.rows(), {("west", 40): 1})

    def test_cycle_does_not_hold_itself_up(self):
        live = starts.reach(edges).start()
        live.push(insert={starts: [("x", 0)], edges: [(0, 1), (1, 2), (2, 1)]})
        self.assertEqual(set(live.rows()), {("x", 0), ("x", 1), ("x", 2)})
        live.push(delete={edges: [(0, 1)]})
        self.assertEqual(live.rows(), {("x", 0): 1})

    def test_cycle_at_rank_boundary(self):
        """Cut the only path to a cycle just before, across and after 8-bit wraparound."""
        for a in (254, 255, 256, 511):
            with self.subTest(cycle=(a, a + 1)), starts.reach(edges).start() as live:
                # The chain gives node i rank i. The last edge points back to a.
                chain = [(i, i + 1) for i in range(a + 1)]
                live.push(insert={starts: [("x", 0)], edges: chain + [(a + 1, a)]})
                self.assertEqual(live.rows(), {("x", i): 1 for i in range(a + 2)})

                delta = live.push(delete={edges: [(a - 1, a)]})
                self.assertCountEqual(delta, [(("x", a), -1), (("x", a + 1), -1)])
                self.assertEqual(live.rows(), {("x", i): 1 for i in range(a)})

    def test_expressions(self):
        t = table("t", a=int, b=int, s=str, f=bool)
        q = t.where(((col("a") > 1) & ~col("f")) | (col("s") == 'q"\\\n(')).select(
            "s", x=2 * col("a") - col("b"), y=-col("b"), z=col("a") <= col("b"))
        live = q.start()
        live.push(insert={t: [(2, 5, "é", False), (2, 5, "n", True), (0, 1, 'q"\\\n(', True)]})
        self.assertEqual(live.rows(), {("é", -1, -5, True): 1, ('q"\\\n(', -1, -1, True): 1})

    def test_every_comparison(self):
        ops = [operator.eq, operator.ne, operator.lt, operator.le, operator.gt, operator.ge]
        for typ, values in [(int, [-1, 0, 1]), (str, ["", "a", "b", "é"]), (bool, [False, True])]:
            t = table("t", a=typ, b=typ)
            q = t.select("a", "b", **{f"r{i}": f(col("a"), col("b")) for i, f in enumerate(ops)})
            live = q.start()
            pairs = [(a, b) for a in values for b in values]
            live.push(insert={t: pairs})
            self.assertEqual(live.rows(), {(a, b, *(f(a, b) for f in ops)): 1 for a, b in pairs})

    def test_big_integers(self):
        t = table("t", a=int)
        live = t.group_by().sum(col("a") * col("a"), "s").start()
        for v in (2**63 - 1, -2**63, 2**63, -2**63 - 1, 10**40):
            live.push(insert={t: [(v,)]})
            self.assertEqual(live.rows(), {(v * v,): 1})
            live.push(delete={t: [(v,)]})
        live = t.start()
        for v in (2**63 - 1, -2**63, 2**63, -2**63 - 1):
            self.assertEqual(live.push_counts([(t, (v,), v)]), [((v,), v)])

    def test_large_literals_cells_and_counts(self):
        t = table("t", a=int)
        n = -(10**5000 + 123)
        with t.where(col("a") == n).start() as live:
            self.assertEqual(live.push_counts([(t, (n,), n)]), [((n,), n)])
            self.assertEqual(live.rows(), {(n,): n})
            self.assertEqual(live.push_counts([(t, (n,), -n)]), [((n,), -n)])
            self.assertEqual(live.rows(), {})

    def test_any_column_name(self):
        """Names of Python parameters are ordinary column names."""
        t = table("t", name=str, columns=int, self=int)
        q = t.select("name", self=col("columns") + col("self"))
        self.assertEqual(q.start().push(insert={t: [("a", 1, 2)]}), [(("a", 3), 1)])

    def test_unusual_rows(self):
        """Every way a row can be packed must give the same answer."""
        class MyInt(int):
            pass
        wide = table("wide", {f"c{i}": int for i in range(20)})
        live = wide.start()
        rows = [tuple(range(20)), tuple([2**70] * 20), [MyInt(5)] * 20]
        live.push(insert={wide: rows})
        self.assertEqual(live.rows(), {tuple(r): 1 for r in rows})
        t = table("t", a=int, s=str, f=bool)
        live = t.start()
        rows = [(1, "é", True), (2**70, "", False), [MyInt(3), "x", True]]
        live.push(insert={t: iter(rows)})
        self.assertEqual(live.rows(), {tuple(r): 1 for r in rows})
        live.push(delete={t: rows})
        self.assertEqual(live.rows(), {})
        ints = table("t", a=int, b=int).start()
        for bad in [(1, True), (True, 1)]:
            with self.assertRaises(Error):
                ints.push(insert={"t": [(1, 1), bad]})
        self.assertEqual(ints.rows(), {})

    def test_empty_text_zero_bytes_and_empty_change(self):
        t = table("t", s=str)
        live = t.start()
        self.assertEqual(live.push(), [])
        live.push(insert={"t": [("",), ("a\0b",)]})
        self.assertEqual(live.rows(), {("",): 1, ("a\0b",): 1})


class Refusals(unittest.TestCase):
    def test_queries(self):
        t = table("t", a=int, s=str)
        for q, msg in [
            (t.where(col("nope") > 1), "no column 'nope'; there are: a, s"),
            (t.where(col("a") == "x"), "'=' cannot be applied to int and str"),
            (t.where(col("a")), "'filter' needs a bool, not int"),
            (t.group_by("a").sum("s"), "'sum' needs an int, not str"),
            (t.group_by("a").count("a"), "column 'a' appears twice; rename one with select"),
            (t.join(t, on={"a": "s"}), "cannot join int column a to str column s"),
            (t.join(t, on="a"), "column 's' appears twice; rename one with select"),
            (t.union(edges), "'union' needs both sides to have the same column types"),
            (t.closure(), "'closure' needs both ends of an edge to have the same type"),
        ]:
            with self.assertRaises(Error) as e:
                q.start()
            self.assertEqual(str(e.exception), msg)

    def test_text(self):
        deep = "(distinct " * 5000 + "(table t)" + ")" * 5000
        for text in ["", "(", ")", "()", "(query)", "(query (tables) (table t))", '(query "', "x",
                     f"(query (tables (table t (a int))) {deep})",
                     "(query (tables (table t (a float))) (table t))",
                     "(query (tables (table t (a int)) (table t (a int))) (table t))",
                     "(query (tables (table t (a int))) (table t)) extra", "\0"]:
            with self.assertRaises(Error, msg=text[:40]):
                Live(text)

    def test_changes_are_all_or_nothing(self):
        t = table("t", a=int)
        live = t.start()
        live.push(insert={t: [(1,)]})
        for rows in [[(2,), ("x",)], [(2,), (True,)], [(2,), (1, 2)], [(2,), ()]]:
            with self.assertRaises(Error):
                live.push(insert={t: rows})
        for rows, width in [([(2,), (1, 2)], 2), ([(2,), ()], 0), ([(1, 2), (2,)], 2)]:
            with self.assertRaises(Error) as e:
                live.push(insert={t: rows})
            self.assertEqual(str(e.exception), f"table 't' has 1 columns, but a row has {width}")
        with self.assertRaises(Error):
            live.push(insert={"other": [(1,)]})
        for bad in [(1.5,), (None,)]:
            with self.assertRaises(TypeError):
                live.push(insert={t: [(2,), bad]})
        self.assertEqual(live.rows(), {(1,): 1})

    def test_closed(self):
        with orders.start() as live:
            pass
        live.close()
        with self.assertRaises(ValueError):
            live.rows()

    def test_misuse(self):
        with self.assertRaises(TypeError):
            bool(col("a") == 1)
        for n in ["a b", "", "1a", "true", "x)"]:
            with self.assertRaises(ValueError):
                col(n)
        with self.assertRaises(ValueError):
            orders.join(table("orders", customer=str), on="customer")


class Random(unittest.TestCase):
    """Compares results with plain Python code after every change."""

    def test_against_python(self):
        rng = random.Random(7)
        joined = orders.join(customers, on="customer")
        queries = {
            "sum": joined.group_by("region").sum("amount"),
            "count": joined.group_by("region").count(),
            "min": joined.group_by("region").min("amount"),
            "max": joined.group_by("region").max("amount"),
            "distinct": joined.select("region").distinct(),
            "reach": customers.select(tag=col("region"), node=col("customer")).reach(orders),
        }
        for _ in range(25):
            lives = {k: q.start() for k, q in queries.items()}
            o, c = Counter(), Counter()
            for _ in range(30):
                ins, dels = defaultdict(list), defaultdict(list)
                for _ in range(rng.randrange(4)):
                    ins["orders"].append((rng.randrange(5), rng.randrange(5)))
                    ins["customers"].append((rng.randrange(5), rng.choice("né")))
                for name, have in (("orders", o), ("customers", c)):
                    present = list(have.elements())
                    dels[name] = rng.sample(present, min(len(present), rng.randrange(4)))
                    have.subtract(dels[name])
                    have.update(ins[name])
                for k, live in lives.items():
                    before = Counter(live.rows())
                    for row, n in live.push(ins, dels):
                        before[row] += n
                    after = live.rows()
                    self.assertEqual({r: n for r, n in before.items() if n}, after)
                    self.assertEqual(after, self.expected(k, o, c), k)

    @staticmethod
    def expected(kind, o, c):
        if kind == "reach":
            seen = {(tag, node) for node, tag in c.elements()}
            while True:
                more = {(t, b) for t, a in seen for (x, b) in o.elements() if x == a} - seen
                if not more:
                    return {r: 1 for r in seen}
                seen |= more
        groups = defaultdict(list)
        for k, amount in o.elements():
            for k2, region in c.elements():
                if k == k2:
                    groups[region].append(amount)
        if kind == "distinct":
            return {(r,): 1 for r in groups}
        f = {"sum": sum, "count": len, "min": min, "max": max}[kind]
        return {(r, f(v)): 1 for r, v in groups.items()}


class Threads(unittest.TestCase):
    def test_close_waits_for_read(self):
        reading, closing, resume = threading.Event(), threading.Event(), threading.Event()
        view = _engine._lib.dbspmini_view_bytes

        def paused_view(*args):
            # Pause after reading so even a premature close cannot pass a freed handle to C.
            view(*args)
            reading.set()
            self.assertTrue(resume.wait(5))

        def close():
            closing.set()
            live.close()

        with orders.start() as live, patch.object(_engine._lib, "dbspmini_view_bytes", paused_view):
            live.push(insert={orders: [(1, 25)]})
            with ThreadPoolExecutor(2) as pool:
                read = pool.submit(live.rows)
                try:
                    self.assertTrue(reading.wait(5))
                    closed = pool.submit(close)
                    self.assertTrue(closing.wait(5))
                    self.assertFalse(wait([closed], timeout=0.1).done)
                finally:
                    resume.set()
                self.assertEqual(read.result(), {(1, 25): 1})
                closed.result()
            with self.assertRaises(ValueError):
                live.rows()

    def test_small_stack(self):
        """Large changes and deep queries must not need a deep stack."""
        t, wrong = table("t", a=int, b=int), []

        def work():
            try:
                n = 200_000
                q = t.join(t.select("a", c=col("b")), on="a").select("a", "b").distinct()
                live = q.union(q).minus(q).group_by().max("a").start()
                live.push(insert={t: [(i, i) for i in range(n)]})
                assert live.rows() == {(n - 1,): 1}
                live.push(delete={t: [(i, i) for i in range(n)]})
                assert live.rows() == {}
                live = t.closure().start()
                live.push(insert={t: [(0, i) for i in range(1, n)]})
                assert len(live.rows()) == n - 1
                q = t
                for _ in range(195):
                    q = q.distinct()
                live = q.start()
                live.push(insert={t: [(1, 1)]})
                assert live.rows() == {(1, 1): 1}
            except BaseException as e:
                wrong.append(e)

        old = threading.stack_size(256 * 1024)
        try:
            thread = threading.Thread(target=work)
            thread.start()
        finally:
            threading.stack_size(old)
        thread.join()
        self.assertEqual(wrong, [])

    def test_many_threads(self):
        t = table("t", a=int)
        shared, wrong = t.group_by().count().start(), []

        def work(n):
            own = t.group_by().sum("a", "s").start()
            for i in range(200):
                own.push(insert={t: [(i,)]})
                shared.push(insert={t: [(n * 1000 + i,)]})
            if own.rows() != {(19900,): 1}:
                wrong.append(n)

        threads = [threading.Thread(target=work, args=(n,)) for n in range(16)]
        [x.start() for x in threads]
        [x.join() for x in threads]
        self.assertEqual(wrong, [])
        self.assertEqual(shared.rows(), {(3200,): 1})


if __name__ == "__main__":
    unittest.main()
