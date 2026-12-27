"""Talks to libdbspmini. The byte format is described in DBSPminiFFI/Wire.lean."""

from __future__ import annotations

import ctypes
import os
import struct
import sys
import threading
import weakref
from decimal import Decimal
from pathlib import Path
from typing import Any, Dict, Iterable, List, Mapping, Tuple, Union

ABI = 2
Row = Tuple[Union[int, str, bool], ...]


class Error(Exception):
    """The engine refused a query or a change, or a file could not be used.
    A refused change has no effect."""


def _load() -> ctypes.CDLL:
    file = "libdbspmini.dylib" if sys.platform == "darwin" else "libdbspmini.so"
    here = Path(__file__).resolve().parent
    if "DBSPMINI_LIB" in os.environ:
        places = [Path(os.environ["DBSPMINI_LIB"])]
    else:
        places = [here / file, here.parents[1] / "lib" / file]
    for p in places:
        if p.exists():
            break
    else:
        raise ImportError(f"{file} not found in {', '.join(map(str, places))}; "
                          "run bindings/build.sh or set DBSPMINI_LIB to its path")
    lib = ctypes.CDLL(str(p))
    ptr, size = ctypes.c_void_p, ctypes.c_size_t
    out = [ctypes.POINTER(ptr), ctypes.POINTER(size)]
    for name, result, args in [
        ("abi", ctypes.c_int, []),
        ("open", ptr, [ctypes.c_char_p, ctypes.POINTER(ptr)]),
        ("open_file", ptr, [ctypes.c_char_p, ctypes.c_char_p, ctypes.c_int, ctypes.POINTER(ptr)]),
        ("sync", ctypes.c_int, [ptr, ctypes.POINTER(ptr)]),
        ("compact", ctypes.c_int, [ptr, ctypes.POINTER(ptr)]),
        ("close", None, [ptr]),
        ("free", None, [ptr]),
        ("columns", ctypes.c_char_p, [ptr]),
        ("push_bytes", ctypes.c_int, [ptr, ctypes.c_char_p, size, *out, ctypes.POINTER(ptr)]),
        ("view_bytes", None, [ptr, *out]),
    ]:
        f = getattr(lib, "dbspmini_" + name)
        f.restype, f.argtypes = result, args
    if lib.dbspmini_abi() != ABI:
        raise ImportError(f"{p} is a different version of the engine; rebuild it")
    return lib


_lib = _load()


def _take_error(p: ctypes.c_void_p) -> Error:
    # A Unix path in the diagnostic can contain arbitrary non-UTF-8 bytes.
    try:
        return Error(ctypes.string_at(p).decode(errors="backslashreplace"))
    finally:
        _lib.dbspmini_free(p)


def _take_bytes(p: ctypes.c_void_p, n: ctypes.c_size_t) -> bytes:
    try:
        return ctypes.string_at(p, n.value)
    finally:
        _lib.dbspmini_free(p)


def _text(s: str) -> bytes:
    b = s.encode()
    return struct.pack("<I", len(b)) + b


def _int_text(v: int) -> str:
    """Keep exact integers without changing Python's process-wide digit limit."""
    n = int(v)
    try:
        return str(n)
    except ValueError:
        return str(Decimal(n))


def _value(v: Any) -> bytes:
    if isinstance(v, bool):
        return b"\x02\x01" if v else b"\x02\x00"
    if isinstance(v, int):
        if -(1 << 63) <= v < 1 << 63:
            return struct.pack("<Bq", 0, v)
        return b"\x03" + _text(_int_text(v))
    if isinstance(v, str):
        return b"\x01" + _text(v)
    raise TypeError(f"expected int, str or bool, not {type(v).__name__}")


_INT, _BOOL = struct.Struct("<Bq"), (b"\x02\x00", b"\x02\x01")
_HEADER = struct.Struct("<II")
# Packs a count and a row of int cells in one go, by number of cells.
_INT_ROWS = [struct.Struct("<" + "Bq" * (n + 1)) for n in range(17)]


def _row(row: Tuple[Any, ...], count: int) -> bytes:
    """One row and its count. Exact ints that fit in 64 bits take the short way."""
    kinds = set(map(type, row))
    try:
        if kinds == {int} and len(row) < len(_INT_ROWS):
            cells = [0] * (2 * len(row) + 2)
            cells[1] = count
            cells[3::2] = row
            return _INT_ROWS[len(row)].pack(*cells)
        if kinds <= {int, str, bool}:
            out = [_INT.pack(0, count)]
            for v in row:
                t = type(v)
                if t is int:
                    out.append(_INT.pack(0, v))
                elif t is str:
                    b = v.encode()
                    out.append(b"\x01" + len(b).to_bytes(4, "little") + b)
                else:
                    out.append(_BOOL[v])
            return b"".join(out)
    except struct.error:
        pass  # an int beyond 64 bits
    return _value(count) + b"".join(map(_value, row))


def _runs(table: Any, rows: Iterable[Row], count: int) -> Iterable[bytes]:
    """Encode rows of one table. Rows of equal width share a header."""
    name = table if isinstance(table, str) else getattr(table, "name", "")
    if not name:
        raise TypeError("rows go into tables, not into other queries")
    if isinstance(count, bool) or not isinstance(count, int):
        raise TypeError("a row's count must be an int")
    head = _text(name)
    width, run = -1, []
    for row in rows:
        if type(row) is not tuple:
            if isinstance(row, str):
                raise TypeError(f"a row must be a tuple, not the text {row!r}")
            row = tuple(row)
        if len(row) != width:
            if run:
                yield head + _HEADER.pack(width, len(run))
                yield from run
            width, run = len(row), []
        run.append(_row(row, count))
    if run:
        yield head + _HEADER.pack(width, len(run))
        yield from run


def _decode(b: bytes) -> List[Tuple[Row, int]]:
    pos = 0

    def value() -> Any:
        nonlocal pos
        tag = b[pos]
        if tag == 0:
            pos += 9
            return struct.unpack_from("<q", b, pos - 8)[0]
        if tag == 2:
            pos += 2
            return b[pos - 1] != 0
        n = struct.unpack_from("<I", b, pos + 1)[0]
        s = b[pos + 5:pos + 5 + n].decode()
        pos += 5 + n
        if tag != 3:
            return s
        # Only the engine emits these decimal digits. A computed result can
        # exceed Python's conversion limit even when all inputs fit.
        try:
            return int(s)
        except ValueError:
            return int(Decimal(s))

    rows = []
    while pos < len(b):
        count = value()
        width = struct.unpack_from("<I", b, pos)[0]
        pos += 4
        rows.append((tuple([value() for _ in range(width)]), count))
    return rows


Rows = Mapping[Any, Iterable[Row]]


class Live:
    """A running query and its up-to-date result."""

    def __init__(self, text: str, path: Union[None, str, bytes, "os.PathLike[Any]"] = None,
                 sync: bool = True):
        """Start a query given as text. Usually called through Query.start(), which
        explains the arguments."""
        if "\0" in text:
            raise Error("a query cannot contain a zero character")
        err = ctypes.c_void_p()
        if path is None:
            db = _lib.dbspmini_open(text.encode(), ctypes.byref(err))
        else:
            name = os.fsencode(path)
            if b"\0" in name:
                raise ValueError("a path cannot contain a zero character")
            db = _lib.dbspmini_open_file(text.encode(), name, bool(sync), ctypes.byref(err))
        if not db:
            raise _take_error(err)
        # ctypes releases the GIL. Keep close() out from the open check until
        # C returns, including the time before C acquires its own query lock.
        self._lock = threading.Lock()
        self._db = db
        self._close = weakref.finalize(self, _lib.dbspmini_close, db)
        #: The result's columns and their types, in order.
        self.columns: Dict[str, str] = dict(
            line.split(" ") for line in _lib.dbspmini_columns(db).decode().split("\n"))

    def push(self, insert: Rows = {}, delete: Rows = {}) -> List[Tuple[Row, int]]:
        """Apply one change, all of it or none of it, and return what changed in
        the result: (row, count) pairs, with negative counts for removed rows.
        Tables are given as table objects or names."""
        return self._push(b"".join(
            part for tables, n in ((delete, -1), (insert, 1))
            for t, rows in tables.items() for part in _runs(t, rows, n)))

    def push_counts(self, changes: Iterable[Tuple[Any, Row, int]]) -> List[Tuple[Row, int]]:
        """Like push, for (table, row, count) triples."""
        return self._push(b"".join(
            part for t, row, n in changes for part in _runs(t, [row], n)))

    def _push(self, data: bytes) -> List[Tuple[Row, int]]:
        p, size, err = ctypes.c_void_p(), ctypes.c_size_t(), ctypes.c_void_p()
        with self._lock:
            if _lib.dbspmini_push_bytes(self._open(), data, len(data), ctypes.byref(p),
                                        ctypes.byref(size), ctypes.byref(err)):
                raise _take_error(err)
        return _decode(_take_bytes(p, size))

    def rows(self) -> Dict[Row, int]:
        """The whole current result: each row and how many times it occurs."""
        p, size = ctypes.c_void_p(), ctypes.c_size_t()
        with self._lock:
            _lib.dbspmini_view_bytes(self._open(), ctypes.byref(p), ctypes.byref(size))
        return dict(_decode(_take_bytes(p, size)))

    def sync(self) -> None:
        """Wait until every change is on the disk. Only needed with sync=False."""
        self._file("sync")

    def compact(self) -> None:
        """Shrink the file, which grows with every change, to the rows now present."""
        self._file("compact")

    def _file(self, action: str) -> None:
        err = ctypes.c_void_p()
        with self._lock:
            if getattr(_lib, "dbspmini_" + action)(self._open(), ctypes.byref(err)):
                raise _take_error(err)

    def close(self) -> None:
        """Free the engine's memory, and the file if there is one, now rather than when
        this is garbage collected."""
        with self._lock:
            self._close()

    def _open(self) -> int:
        if not self._close.alive:
            raise ValueError("this query is closed")
        return self._db

    def __enter__(self) -> "Live":
        return self

    def __exit__(self, *_: object) -> None:
        self.close()
