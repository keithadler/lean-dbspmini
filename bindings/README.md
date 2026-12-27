# dbspmini from C, Python and Rust

One library, `libdbspmini`, holds the proved engine and a small C interface. Lean's
runtime comes with it: inside the library on macOS, in a second file on Linux.
Programs that use it do not need Lean. Building it does. Rust users can
[let Cargo handle the build](#rust) or use the prebuilt starter.

```bash
bindings/build.sh   # writes bindings/lib/libdbspmini.dylib or .so
```

```bash
bindings/test.sh    # builds, tests every binding, and checks that they agree
```

To make a Rust distribution from a clean checkout, run `bindings/build.sh`
and then `bindings/rust/package.sh`. The latter verifies the source crate and
writes a platform archive to `bindings/rust/target/`. CI tests the extracted
starter in a separate job without Lean.

## Python

Python 3.9 or later, no dependencies. Put `bindings/python` on `PYTHONPATH`, and
set `DBSPMINI_LIB` to the library's path if you move it.

```python
from dbspmini import table, col

orders = table("orders", customer=int, amount=int)
customers = table("customers", customer=int, region=str)
revenue = orders.join(customers, on="customer").group_by("region").sum("amount", "revenue")

live = revenue.start()
live.push(insert={orders: [(1, 25)], customers: [(1, "west")]})  # [(('west', 25), 1)]
live.push(delete={orders: [(1, 25)]}, insert={orders: [(1, 40)]})
live.rows()                                                      # {('west', 40): 1}
```

Queries have `where`, `select`, `join`, `union`, `minus`, `distinct`, `reach`,
`closure`, and `group_by(...)` followed by `count`, `sum`, `min` or `max`.
`revenue.text` is the query text to use from C or Rust.

## Rust

From the repository, run
`cargo run --manifest-path bindings/rust/Cargo.toml --example revenue`.
The [Rust guide](rust/README.md) covers dependencies and deployment.

```rust
use dbspmini::{query, row, Change, Live};

let mut live = Live::open(query! {
    orders(customer: int, amount: int);
    => orders.sum([customer], amount, total)
})?;
let mut change = Change::new();
change.insert("orders", row![1, 25]).insert("orders", row![1, 10]);
let changed = live.push(&change)?;
assert_eq!(changed[0].values, row![1, 35]);
```

`query!` builds a static string. Use `Live::open` or `Live::open_file` with
that string or with the [full query syntax](#query-text) below.

## C

See [`c/dbspmini.h`](c/dbspmini.h), and [`c/replay.c`](c/replay.c) for a complete program.

```c
dbspmini *db = dbspmini_open(query, &error);
dbspmini_change *c = dbspmini_change_new();
dbspmini_row(c, "orders", 1, 2);   /* insert one row of two cells */
dbspmini_int(c, 1);
dbspmini_int(c, 25);
dbspmini_rows *rows;
if (dbspmini_push(db, c, &rows, &error) == 0)
  while (dbspmini_next(rows)) { /* dbspmini_count(rows), dbspmini_cell(rows, i) */ }
```

## Query text

    (query (tables (table NAME (COLUMN TYPE) ...) ...) Q)

`TYPE` is `int` (any size), `str` or `bool`. `Q` is one of:

| text | result |
|---|---|
| `(table NAME)` | the rows of a table |
| `(filter Q E)` | rows where `E` is true |
| `(select Q (NAME E) ...)` | computed columns |
| `(union Q Q)`, `(minus Q Q)` | row counts added, or subtracted |
| `(distinct Q)` | each present row once |
| `(join Q Q (LEFT RIGHT) ...)` | left columns, then right columns except its keys |
| `(count Q (KEY ...) NAME)` | rows per group |
| `(sum Q (KEY ...) E NAME)`, also `min`, `max` | one value per group |
| `(reach Q Q)` | from (tag, node) rows along (from, to) edges |
| `(closure Q)` | all pairs joined by a path |

`E` is a column name, a number, `"text"` (escape `"` and `\` with `\`), `true`,
`false`, `(not E)`, or `(OP E E)` with `+ - * = != < <= > >= and or`.

A query used twice in the text is computed twice.

## What is proved, and what is tested

**Proved:** every query you can write becomes a `Query` in Lean, which cannot
exist without its correctness proof. `Session.view_correct` states the result for
this library: after any decoded changes, the rows held are those of a full
recomputation. `Session.reopen_correct` states that adding up saved changes gives the same
result as replaying them, and `Session.snapshot_correct` that compacting keeps every count.

**Tested, not proved:** reading the query text, turning rows into bytes and back,
and the C, Python and Rust code, including everything about files. The tests cut a file at
every byte, change every byte, lose random blocks, kill the program while it writes, and
fill the disk. They also compare answers with SQLite and feed in damaged queries and changes. What each word of the query text means is
*defined* by `Plan.query` in [`Compile.lean`](../DBSPminiFFI/Compile.lean), which
is short enough to read.

## Behaviour

- A change applies completely or, on error, not at all.
- Integers never wrap. Ones beyond 64 bits arrive as `int` in Python, `BigInt` in
  Rust, and `DBSPMINI_BIGINT` in C.
- Deleting a row that is not there gives it a negative count, to be cancelled by a
  later insert.
- Calls may come from any thread. Different queries run at the same time; calls on
  the same query take turns. Python’s `close()` waits for an active engine call
  to finish. In C, finish all calls on a query before closing it.
- There are no floating-point or null values.
- If memory runs out inside the engine, the process ends.

## Speed

Run `cargo run --release --example bench` in `bindings/rust`. It replaces one
order amount at a time, averages 10,000 changes per size, and checks every final
regional total. On one local Apple silicon run with a million orders, the
engine took **4.2 µs** per change, a specialized Rust update took **50.5 ns**
and full Rust recomputation took **24.06 ms**. The first engine load took 1.23 s.

The specialized loop knows the old amount and uses fixed customer assignments.
It looks up the region in one hash map and updates the total in another. The
engine processes a delete and insert through the binding and maintains the
join for changes on either side. These times exclude disk persistence.


Earlier measurements of the same query on Apple silicon (`bench.py` and
`cargo run --release --example bench`):

| orders | change, Rust | change, Python | first load, Rust | first load, Python | from scratch, plain Rust | from scratch, plain Python |
|---:|---:|---:|---:|---:|---:|---:|
| 1000 | 3.7 µs | 11.6 µs | 0.9 ms | 1.8 ms | 0.03 ms | 0.11 ms |
| 10000 | 3.5 µs | 11.8 µs | 7.1 ms | 14.8 ms | 0.23 ms | 1.11 ms |
| 100000 | 3.8 µs | 13.1 µs | 87.9 ms | 166.9 ms | 2.17 ms | 11.08 ms |
| 1000000 | 4.5 µs | 12.8 µs | 1224.1 ms | 1849.3 ms | 25.60 ms | 126.54 ms |

Loading is still the weak point: the first load is many times slower than computing
the answer once by hand. Load many rows in one `push` rather than one at a time,
and rows of the same table together.

## Saving to a file

| | Python | Rust | C |
|---|---|---|---|
| open or create | `query.start(path)` | `Live::open_file(text, path, Save::EveryChange)` | `dbspmini_open_file(text, path, 1, &error)` |
| faster pushes | `query.start(path, sync=False)` | `Save::OnSync` | `0` instead of `1` |
| wait for the disk | `live.sync()` | `live.sync()` | `dbspmini_sync` |
| shrink the file | `live.compact()` | `live.compact()` | `dbspmini_compact` |

**What a crash can lose.** With `sync` on, each successful push waits for a
disk flush. With `sync` off, acknowledged changes survive a program crash, but a
power failure can lose changes since the last successful `sync()`. Both modes
rely on the filesystem and device honoring flushes. Recovery keeps a prefix
of whole changes.

**What your program can lose.** The change a push returns is reported once and is not
saved. If the program stops after the push returns and before it has used that change, the
file has the change and the program's own copy of the result does not. Nothing reports it
again when the file is opened. So anything kept up to date from returned changes must be
built again from the rows held (`rows()` in Python, `dbspmini_view` in C) each time a file
is opened. A test kills a program at exactly that moment and checks that the rebuilt copy
equals computing from scratch.

**What it costs.** Revenue per region over 1,000,000 orders, from Rust on an Apple silicon
Mac (`cargo run --release --example save`):

| | one change | reopen |
|---|---:|---:|
| not saved | 3.6 µs | – |
| `sync` off | 5.8 µs | 1.5 s after 100,000 changes, 0.8 s once compacted |
| `sync` on | 4.2 ms | |

With `sync` on almost all of the time is the disk's, and it is the same for one row or
many, so push rows together.

- The file grows with every change until you call `compact`, which takes about 2.5 s for
  a million rows, and pushes to that query wait. A crash leaves the old or new file
  intact. An interrupted write may also leave a temporary snapshot beside it
  (for example, `data.dbsp.abc123`). Reopening ignores these files.
  Only remove a leftover once you know it belongs to the interrupted write.
- Use a symbolic link if a journal needs another name. Compaction and
  initialization of an empty file replace one directory entry. The engine
  refuses these operations on files with multiple hard links to keep the
  names from diverging. An existing journal still accepts pushes and syncs.
- Leave the file and its directory alone while open. Before a push, sync or
  compaction, the engine checks that the path still names the same file with the
  expected length. If the check fails, saving stops until you reopen the file.
  This cannot detect edits in place that preserve the length or changes made
  between a check and a write.
- The file holds the rows pushed, not the result. Any query over exactly the same tables
  can open it, but only one at a time.
- Recovery refuses a damaged record when a later header confirms it was saved.
  Otherwise it treats the damaged record and everything after it as an interrupted
  write and drops them. Compaction now adds a 32-byte empty record after a nonempty
  snapshot to protect it before the next push. Older snapshots lack this protection
  until compacted again. Truncation that removes the confirming header can still
  look like an interrupted write.
- A failed append that rolls back leaves the file unchanged. If flushing the
  journal fails, the last write may already be present. The query stops accepting
  changes. Close it, reopen it and check the saved state before retrying.
- On macOS the engine requests a full device flush. If the filesystem does not
  support it, the engine falls back to `fsync`, which may leave data in the
  device cache. A reported I/O failure stops the save.
- After a fork, only the process that opened a file can change it.
- Use a local disk. Locks and flushes are not reliable on every network drive.

The format is described in [`journal.h`](c/journal.h).

## Threads

Each query has its own lock, so threads that each run their own query do not wait for
each other. From Rust on an Apple silicon Mac with 8 fast cores, each thread
loading 100,000 orders and then changing one at a time:

| threads | changes per second | loads per second |
|---:|---:|---:|
| 1 | 280,000 | 12 |
| 2 | 470,000 | 26 |
| 4 | 910,000 | 46 |
| 8 | 1,390,000 | 69 |

Python gains little from threads, because it runs its own part of the work, packing
and unpacking rows, one thread at a time. Use several processes there. One query never
uses more than one core.

Run it with `cargo run --release --example parallel` in `bindings/rust`.

## Platforms and licences

Every push is built and tested on these systems, and the Python package is then
installed and tested on machines without Lean.

| | Runs on | Files to ship | Python package |
|---|---|---|---:|
| macOS, Apple silicon | macOS 15 or later | `libdbspmini.dylib` (3.3 MB) | 0.8 MB |
| Linux, x86-64 and ARM | glibc 2.34 or later: Ubuntu 22.04, Debian 12, RHEL 9 | `libdbspmini.so` (0.5 MB) and `libleanshared.so` (about 250 MB) | about 60 MB |

On Linux keep the two files in the same folder. Lean's small static runtime is
compiled for programs only and is not safe inside a shared library there. Intel Macs
and Windows are not supported.

To build the Python package, run `bindings/build.sh`, then
`python -m build --wheel` in `bindings/python`.

The library comes with Lean's runtime (Apache-2.0) and GMP (LGPL-3.0). If you
distribute the built library, their terms apply to it as well; Lean's `LICENSES`
file lists everything its runtime includes.
