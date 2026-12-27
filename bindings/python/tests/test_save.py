"""Saving to a file: nothing acknowledged is lost, and nothing wrong is ever read."""

import os
import random
import signal
import subprocess
import sys
import tempfile
import threading
import unittest
import warnings
from pathlib import Path

from dbspmini import Error, col, table
from dbspmini._engine import _runs

t = table("t", k=str, v=int)
total = t.group_by("k").sum("v")


class Saving(unittest.TestCase):
    def setUp(self):
        folder = tempfile.TemporaryDirectory()
        self.addCleanup(folder.cleanup)
        self.folder = Path(folder.name).resolve()
        self.path = self.folder / "data"

    def rows(self, query=t):
        with query.start(self.path) as live:
            return live.rows()

    def write(self, changes, **options):
        """Push one row at a time. Returns the file's size after each, first the empty one."""
        with t.start(self.path, **options) as live:
            sizes = [self.path.stat().st_size]
            for c in changes:
                live.push(insert={t: [c]})
                sizes.append(self.path.stat().st_size)
        return sizes


class Basics(Saving):
    def test_continues(self):
        with total.start(self.path) as live:
            live.push(insert={t: [("a", 1), ("é\0", 2**80)]})
            live.push(delete={t: [("a", 1), ("gone", 1)]})
            with self.assertRaises(Error):
                live.push(insert={t: [("a", 1), (1, 1)]})
            before = live.rows()
        for again in (False, True):
            with total.start(self.path) as live:
                self.assertEqual(live.rows(), before)
                self.assertEqual(live.push(insert={t: [("a", 7)]}, delete={t: [("a", 7)]}), [])
                live.compact()
                self.assertEqual(live.rows(), before)
        # Another query over the same tables.
        self.assertEqual(self.rows(), {("é\0", 2**80): 1, ("gone", 1): -1})

    def test_boolean_bytes_are_checked_before_saving(self):
        flags = table("flags", enabled=bool)
        batch = b"".join(_runs(flags, [(False,), (True,)], 1))
        with flags.start(self.path, sync=False) as live:
            before = self.path.read_bytes()
            for byte in range(2, 256):
                with self.assertRaisesRegex(Error, "boolean", msg=str(byte)):
                    live._push(batch[:-1] + bytes([byte]))
            with self.assertRaisesRegex(Error, "ends early"):
                live._push(batch[:-1])
            self.assertEqual(live.rows(), {})
            self.assertEqual(self.path.read_bytes(), before)
            live._push(batch)
        self.assertEqual(self.rows(flags), {(False,): 1, (True,): 1})

    def test_replay_legacy_booleans(self):
        # Written by 1a11e13 using raw boolean bytes 2 and 255 in separate pushes.
        # Reopening decodes the first record separately from subsequent records.
        flags = table("flags", enabled=bool)
        self.path.write_bytes(bytes.fromhex(
            "444253504d494e49010000001c0000000c9e3315287461626c6520666c616773"
            "2028656e61626c656420626f6f6c29291c000000000000003000000000000000"
            "300000000000000065c1508aa3bb075505000000666c61677301000000010000"
            "0000010000000000000002021c000000000000006c000000000000006c000000"
            "00000000c44f5c491a0edada05000000666c6167730100000001000000000100"
            "00000000000002ff"
        ))
        with flags.start(self.path) as live:
            self.assertEqual(live.rows(), {(True,): 2})
            live.compact()
            live.push(insert={flags: [(False,)]})
        self.assertEqual(self.rows(flags), {(True,): 2, (False,): 1})

    def test_large_result_after_commit(self):
        # Each input fits Python's default decimal conversion limit. Their
        # product exceeds it, and the push has already committed by decode time.
        n = 10**2500 + 1
        query = t.select(square=col("v") * col("v"))
        with query.start(self.path) as live:
            self.assertEqual(live.push(insert={t: [("a", n)]}), [((n * n,), 1)])
        self.assertEqual(self.rows(query), {(n * n,): 1})

    def test_agrees_with_memory(self):
        rng = random.Random(1)
        memory, saved = total.start(), total.start(self.path, sync=False)
        for _ in range(1500):
            change = [(t, (rng.choice("abc"), rng.randint(-3, 3)), rng.randint(-2, 2))
                      for _ in range(rng.randint(0, 3))]
            self.assertEqual(sorted(memory.push_counts(change)), sorted(saved.push_counts(change)))
            action = rng.random()
            if action < 0.03:
                saved.compact()
            elif action < 0.06:
                saved.close()
                saved = total.start(self.path, sync=False)
            self.assertEqual(memory.rows(), saved.rows())
        saved.close()

    def test_compact_shrinks(self):
        with t.start(self.path, sync=False) as live:
            for i in range(500):
                live.push(insert={t: [("a", i)]}, delete={t: [("a", i - 1)]} if i else {})
            big = self.path.stat().st_size
            live.compact()
            self.assertLess(self.path.stat().st_size, big / 100)
            live.push(insert={t: [("b", 1)]})
        self.assertEqual(self.rows(), {("a", 499): 1, ("b", 1): 1})
        self.assertEqual(os.listdir(self.folder), ["data"])

    def test_threads(self):
        with t.start(self.path, sync=False) as live:
            def work(n):
                for i in range(200):
                    live.push(insert={t: [(str(n), i)]})
                    if i % 50 == n:
                        live.compact()
            threads = [threading.Thread(target=work, args=(n,)) for n in range(8)]
            [x.start() for x in threads]
            [x.join() for x in threads]
        self.assertEqual(self.rows(), {(str(n), i): 1 for n in range(8) for i in range(200)})


class Files(Saving):
    def test_one_at_a_time(self):
        with t.start(self.path) as live:
            for _ in range(2):  # also after the file was replaced
                with self.assertRaisesRegex(Error, "already open"):
                    t.start(self.path)
                live.compact()
        t.start(self.path).close()

    def test_fork(self):
        """A forked child must not write to its parent's file."""
        with t.start(self.path) as live:
            live.push(insert={t: [("a", 1)]})
            with warnings.catch_warnings():
                # Lean's runtime has a background thread, so Python 3.12 and later warn here.
                warnings.simplefilter("ignore", DeprecationWarning)
                pid = os.fork()
            if pid == 0:
                refused = 0
                for action in (lambda: live.push(insert={t: [("child" * 20, 1)]}), live.compact, live.sync):
                    try:
                        action()
                    except Error:
                        refused += 1
                same = live.rows() == {("a", 1): 1}
                live.close()
                os._exit(refused if same else 99)
            self.assertEqual(os.waitstatus_to_exitcode(os.waitpid(pid, 0)[1]), 3)
            live.push(insert={t: [("b", 2)]})
        self.assertEqual(self.rows(), {("a", 1): 1, ("b", 2): 1})

    def test_other_files_are_left_alone(self):
        for content in (b"x", b"important notes " * 100, b"DBSPMINI" + b"\xff" * 100):
            self.path.write_bytes(content)
            with self.assertRaises(Error):
                t.start(self.path)
            self.assertEqual(self.path.read_bytes(), content)

    def test_neighbor_survives_open_and_compaction(self):
        neighbor = self.folder / "data.dbspmini-new"
        with t.start(neighbor) as other:
            other.push(insert={t: [("other", 1)]})
            with t.start(self.path) as live:
                live.push(insert={t: [("main", 2)]})
                live.compact()
            self.assertEqual(self.rows(), {("main", 2): 1})
        with t.start(neighbor) as other:
            self.assertEqual(other.rows(), {("other", 1): 1})

    def test_compact_after_move(self):
        moved = self.folder / "moved"
        with t.start(self.path) as live:
            live.push(insert={t: [("a", 1)]})
            self.path.rename(moved)
            self.path.write_bytes(b"important notes")
            with self.assertRaisesRegex(Error, "cannot save"):
                live.compact()
            self.assertEqual(self.path.read_bytes(), b"important notes")
        with t.start(moved) as live:
            self.assertEqual(live.rows(), {("a", 1): 1})

    def test_replaced_file_rejects_push(self):
        with t.start(self.path) as live:
            live.push(insert={t: [("a", 1)]})
            replacement = self.folder / "replacement"
            replacement.write_bytes(self.path.read_bytes())
            replacement.replace(self.path)  # same length, different file
            with self.assertRaisesRegex(Error, "cannot save"):
                live.push(insert={t: [("b", 2)]})
            self.assertEqual(live.rows(), {("a", 1): 1})
        self.assertEqual(self.rows(), {("a", 1): 1})

    def test_size_change_while_open(self):
        for action in ("push", "sync", "compact"):
            for grow in (False, True):
                with self.subTest(action=action, grow=grow):
                    self.path.unlink(missing_ok=True)
                    with t.start(self.path, sync=False) as live:
                        live.push(insert={t: [("a", 1)]})
                        content = self.path.read_bytes()
                        changed = content + b"extra" if grow else content[:-1]
                        self.path.write_bytes(changed)
                        with self.assertRaisesRegex(Error, "cannot save"):
                            if action == "push":
                                live.push(insert={t: [("b", 2)]})
                            else:
                                getattr(live, action)()
                        self.assertEqual(self.path.read_bytes(), changed)
                        self.assertEqual(live.rows(), {("a", 1): 1})
                        # Restoring the length cannot prove the contents are intact.
                        self.path.write_bytes(content)
                        with self.assertRaises(Error):
                            live.push(insert={t: [("b", 2)]})
                    self.assertEqual(self.rows(), {("a", 1): 1})

    def test_other_tables(self):
        self.write([("a", 1)])
        content = self.path.read_bytes()
        for other in (table("t", k=str, v=str), table("t", v=int, k=str), table("u", k=str, v=int)):
            with self.assertRaisesRegex(Error, "holds the tables"):
                other.start(self.path)
        self.assertEqual(self.path.read_bytes(), content)

    def test_non_utf8_path_preserves_engine_error(self):
        path = os.fsencode(self.folder) + b"/missing/\xff"
        with self.assertRaises(Error) as caught:
            t.start(path)
        self.assertIn("cannot open", str(caught.exception))
        self.assertIn(r"/missing/\xff", str(caught.exception))

    def test_bad_paths(self):
        for bad in (self.folder, self.folder / "no" / "such"):
            with self.assertRaisesRegex(Error, "directory"):
                t.start(bad)
        with self.assertRaises(ValueError):
            t.start("a\0b")
        with self.assertRaises(Error):
            t.where(col("nope") == 1).start(self.path)
        self.assertFalse(self.path.exists(), "a refused query must not create a file")

    def test_compaction_preserves_hard_links(self):
        alias = self.folder / "alias"
        self.write([("a", 1)])
        with t.start(self.path, sync=False) as live:
            os.link(self.path, alias)  # Link count can change after open.
            before = self.path.read_bytes()
            with self.assertRaisesRegex(Error, "hard links"):
                live.compact()
            self.assertTrue(alias.samefile(self.path))
            self.assertEqual(alias.read_bytes(), before)
            with self.assertRaisesRegex(Error, "already open"):
                t.start(alias)
            live.push(insert={t: [("b", 2)]})
            live.sync()
        with t.start(alias) as live:
            self.assertEqual(live.rows(), {("a", 1): 1, ("b", 2): 1})
        alias.unlink()
        with t.start(self.path) as live:
            live.compact()
        self.assertEqual(self.rows(), {("a", 1): 1, ("b", 2): 1})
        self.assertEqual(list(self.folder.iterdir()), [self.path])

    def test_empty_hard_links_are_not_split(self):
        alias = self.folder / "alias"
        self.path.touch()
        os.link(self.path, alias)
        with self.assertRaisesRegex(Error, "hard links"):
            t.start(alias)
        self.assertTrue(alias.samefile(self.path))
        self.assertEqual(self.path.read_bytes(), b"")
        self.assertEqual(set(self.folder.iterdir()), {self.path, alias})

    def test_links_and_permissions_survive(self):
        real = self.folder / "real ü"
        self.path.symlink_to(real)
        self.write([("a", 1)])
        real.chmod(0o640)
        here = os.getcwd()
        os.chdir(self.folder)
        try:
            live = t.start("data")
        finally:
            os.chdir(here)
        with live:
            live.compact()
        self.assertTrue(self.path.is_symlink())
        self.assertEqual(real.stat().st_mode & 0o777, 0o640)
        self.assertEqual(self.rows(), {("a", 1): 1})


class Damage(Saving):
    changes = [("a", 1), ("b", 2), ("c", 3), ("d", 4)]

    def states(self):
        return [dict.fromkeys(self.changes[:n], 1) for n in range(len(self.changes) + 1)]

    def test_cut_anywhere(self):
        """An interrupted write loses that change only, and the file still works."""
        sizes, states = self.write(self.changes), self.states()
        content = self.path.read_bytes()
        for cut in range(1, len(content)):
            self.path.write_bytes(content[:cut])
            if cut < sizes[0]:
                with self.assertRaises(Error):
                    t.start(self.path)
                continue
            whole = sum(s <= cut for s in sizes) - 1
            with t.start(self.path) as live:
                self.assertEqual(live.rows(), states[whole], cut)
                live.push(insert={t: [("new", 1)]})
            self.assertEqual(self.rows(), {**states[whole], ("new", 1): 1}, cut)

    def test_any_changed_byte(self):
        """Damage is reported. Only in the last change can it pass for a crash."""
        sizes, states = self.write(self.changes), self.states()
        content = self.path.read_bytes()
        for i in range(len(content)):
            for flip in (1, 0x80, 0xFF):
                bad = bytearray(content)
                bad[i] ^= flip
                self.path.write_bytes(bad)
                if i >= sizes[-2]:
                    self.assertEqual(self.rows(), states[-2], i)
                else:
                    with self.assertRaises(Error, msg=str(i)):
                        t.start(self.path)
                    self.assertEqual(self.path.read_bytes(), bad)

    def test_power_cut(self):
        """Blocks that were not yet on the disk may be missing in any combination."""
        rng = random.Random(2)
        rows = [("x" * rng.randint(0, 60), i) for i in range(60)]
        for _ in range(300):
            self.path.unlink(missing_ok=True)
            safe = rng.randint(0, len(rows))
            with t.start(self.path, sync=False) as live:
                for r in rows[:safe]:
                    live.push(insert={t: [r]})
                live.sync()
                known = self.path.stat().st_size
                for r in rows[safe:]:
                    live.push(insert={t: [r]})
                content = bytearray(self.path.read_bytes())
            block = rng.choice([16, 64, 512])
            for at in range(known, len(content), block):
                if rng.random() < 0.3:
                    end = min(at + block, len(content))
                    content[at:end] = rng.choice([bytes, rng.randbytes])(end - at)
            self.path.write_bytes(content[:rng.randint(known, len(content))])
            got = self.rows()
            self.assertGreaterEqual(len(got), safe)
            self.assertEqual(got, dict.fromkeys(rows[:len(got)], 1))


    def test_lost_changes_stay_lost(self):
        """What a crash cut off must not come back when new changes take its place."""
        sizes = self.write(self.changes, sync=False)
        content = bytearray(self.path.read_bytes())
        content[sizes[1]:sizes[2]] = bytes(sizes[2] - sizes[1])
        self.path.write_bytes(content)
        with t.start(self.path) as live:
            self.assertEqual(live.rows(), {("a", 1): 1})
            live.push(insert={t: [("n", 1)]})  # as long as the change that was cut off
        self.assertEqual(self.rows(), {("a", 1): 1, ("n", 1): 1})

    def test_damaged_snapshot_is_not_discarded(self):
        header = self.write(self.changes)[0]
        with t.start(self.path) as live:
            live.compact()
        snapshot = self.path.read_bytes()
        # The first record holds all the rows. Damage to its header or payload
        # must leave the file intact for recovery, even before the next push.
        length = int.from_bytes(snapshot[header:header + 8], "little")
        for i in range(header, header + 32 + length):
            damaged = bytearray(snapshot)
            damaged[i] ^= 1
            self.path.write_bytes(damaged)
            with self.assertRaisesRegex(Error, "damaged", msg=str(i)):
                t.start(self.path)
            self.assertEqual(self.path.read_bytes(), damaged)

    def test_missing_or_partial_snapshot_marker(self):
        self.write(self.changes)
        with t.start(self.path) as live:
            live.compact()
        content = self.path.read_bytes()
        # Removing the entire marker gives the layout written by older versions.
        for missing in range(33):
            self.path.write_bytes(content[:len(content) - missing])
            with t.start(self.path) as live:
                self.assertEqual(live.rows(), self.states()[-1])
                live.push(insert={t: [("new", 5)]})
            self.assertEqual(self.rows(), {**self.states()[-1], ("new", 5): 1})

    def test_interrupted_compaction(self):
        self.write(self.changes)
        leftover = self.folder / "data.dbsp.abc123"
        leftover.write_bytes(b"half of a file")
        with t.start(self.path) as live:
            self.assertEqual(live.rows(), self.states()[-1])
            live.compact()
        self.assertEqual(leftover.read_bytes(), b"half of a file")
        self.assertEqual(set(self.folder.iterdir()), {self.path, leftover})
        self.assertEqual(self.rows(), self.states()[-1])


class Crashes(Saving):
    def child(self, code, **options):
        return subprocess.Popen(
            [sys.executable, "-c", "from tests.test_save import *\nimport sys\npath = sys.argv[1]\n" + code,
             str(self.path)],
            cwd=Path(__file__).parents[1], stdout=subprocess.PIPE, **options)

    def test_killed(self):
        """Killed at any moment, also while compacting: every acknowledged change is there."""
        rng = random.Random(3)
        for sync in (True, False):
            self.path.unlink(missing_ok=True)
            start = 0
            for _ in range(12):
                p = self.child(
                    f"live = t.start(path, sync={sync})\n"
                    "i = len(live.rows())\n"
                    "while True:\n"
                    "    live.push(insert={t: [('a', i)]})\n"
                    "    i += 1\n"
                    "    print(i, flush=True)\n"
                    "    if i % 7 == 0: live.compact()\n")
                acknowledged = start
                for _ in range(rng.randint(1, 60)):
                    acknowledged = int(p.stdout.readline())
                p.send_signal(signal.SIGKILL)
                rest = p.stdout.read().split(b"\n")[:-1]
                p.stdout.close()
                p.wait()
                acknowledged = int(rest[-1]) if rest else acknowledged
                got = self.rows()
                self.assertEqual(got, {("a", i): 1 for i in range(len(got))})
                self.assertIn(len(got) - acknowledged, (0, 1))
                # A kill before rename may leave an unfinished snapshot.
                leftovers = set(self.folder.iterdir()) - {self.path}
                self.assertLessEqual(len(leftovers), 1)
                for file in leftovers:
                    self.assertRegex(file.name, r"^data\.dbsp\.[a-zA-Z0-9]{6}$")
                    file.unlink()
                start = len(got)

    def test_killed_before_delta_applied(self):
        """Killed after push returns, before the application applies the change to a view of
        its own: that view is one change behind and the change is not reported again.
        Rebuilt from rows() on reopening, it is what computing from scratch gives."""
        rng = random.Random(5)
        view_path = Path(str(self.path) + ".view")
        bag, pushed = {}, []  # the rows of t, and every change whose push returned

        def from_scratch(changes):
            rows, sums = {}, {}
            for insert, delete in changes:
                for row in insert:
                    rows[row] = rows.get(row, 0) + 1
                for row in delete:
                    rows[row] -= 1
            for (k, v), count in rows.items():
                if count:
                    sums[k] = sums.get(k, 0) + v * count
            return {(k, s): 1 for k, s in sums.items()}

        for _ in range(8):
            p = self.child(
                "import ast, os\n"
                "live = total.start(path, sync=True)\n"
                "view = live.rows()\n"  # the rule: on opening, the view comes from rows()
                "def save():\n"
                "    with open(path + '.tmp', 'w') as f: f.write(repr(view))\n"
                "    os.replace(path + '.tmp', path + '.view')\n"
                "save()\n"
                "print('ready', flush=True)\n"
                "while True:\n"
                "    insert, delete = ast.literal_eval(sys.stdin.readline())\n"
                "    changed = live.push(insert={t: insert}, delete={t: delete})\n"
                "    print('pushed', flush=True)\n"
                "    sys.stdin.readline()\n"  # killed here, or told to go on
                "    for row, count in changed:\n"
                "        view[row] = view.get(row, 0) + count\n"
                "        if not view[row]: del view[row]\n"
                "    save()\n"
                "    print('applied', flush=True)\n",
                stdin=subprocess.PIPE)
            self.assertEqual(p.stdout.readline(), b"ready\n")
            self.assertEqual(eval(view_path.read_text()), from_scratch(pushed))
            n = rng.randint(1, 20)
            for i in range(n):
                last = i == n - 1
                held = [row for row, count in bag.items() if count]
                if held and not last and rng.random() < 0.3:
                    change = ([], [rng.choice(held)])
                    bag[change[1][0]] -= 1
                else:  # the last change of a round always changes the answer
                    change = ([(rng.choice("abc"), rng.randint(1, 9))], [])
                    bag[change[0][0]] = bag.get(change[0][0], 0) + 1
                p.stdin.write(repr(change).encode() + b"\n")
                p.stdin.flush()
                self.assertEqual(p.stdout.readline(), b"pushed\n")
                pushed.append(change)
                if not last:
                    p.stdin.write(b"\n")
                    p.stdin.flush()
                    self.assertEqual(p.stdout.readline(), b"applied\n")
            p.send_signal(signal.SIGKILL)
            p.stdin.close()
            p.stdout.close()
            p.wait()
            # The application's own view missed the last change.
            self.assertEqual(eval(view_path.read_text()), from_scratch(pushed[:-1]))
            self.assertNotEqual(from_scratch(pushed[:-1]), from_scratch(pushed))
            # The file did not. Reopening reports nothing again: rows() is all there is.
            self.assertEqual(self.rows(total), from_scratch(pushed))
            with total.start() as memory:
                for insert, delete in pushed:
                    memory.push(insert={t: insert}, delete={t: delete})
                self.assertEqual(memory.rows(), from_scratch(pushed))

    def test_disk_full(self):
        """A change that does not fit is refused, and the query carries on without it."""
        p = self.child(
            "import resource, os\n"
            "live = total.start(path)\n"
            "live.push(insert={t: [('a', 1)]})\n"
            "size = os.path.getsize(path)\n"
            "resource.setrlimit(resource.RLIMIT_FSIZE, (size + 200, size + 200))\n"
            "try: live.push(insert={t: [('b' * 50, i) for i in range(50)]})\n"
            "except Error as e: assert 'cannot save' in str(e), e\n"
            "else: raise SystemExit('not refused')\n"
            "assert os.path.getsize(path) == size and live.rows() == {('a', 1): 1}\n"
            "live.push(insert={t: [('a', 2)]})\n"
            "resource.setrlimit(resource.RLIMIT_FSIZE, (60, size + 200))\n"
            "try: live.compact()\n"
            "except Error as e: assert 'cannot save' in str(e), e\n"
            "else: raise SystemExit('not refused')\n"
            "assert os.listdir(os.path.dirname(path)) == ['data']\n"
            "resource.setrlimit(resource.RLIMIT_FSIZE, (size + 200, size + 200))\n"
            "live.push(insert={t: [('a', 3)]})\n"
            "assert live.rows() == {('a', 6): 1}\n"
            "print('fine')\n")
        out = p.communicate()[0]
        self.assertEqual((p.returncode, out.strip()), (0, b"fine"))
        self.assertEqual(self.rows(total), {("a", 6): 1})
        self.assertEqual(os.listdir(self.folder), ["data"])


if __name__ == "__main__":
    unittest.main()
