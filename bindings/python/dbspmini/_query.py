"""Builds query text. Names and types are checked by the engine in start()."""

from __future__ import annotations

import os
from typing import Any, Dict, List, Mapping, Sequence, Tuple, Union

from ._engine import Live, _int_text

_TYPES = {int: "int", str: "str", bool: "bool", "int": "int", "str": "str", "bool": "bool"}


def _name(n: str) -> str:
    ok = isinstance(n, str) and n.isascii() and n.isidentifier() and n not in ("true", "false")
    if not ok:
        raise ValueError(f"{n!r} is not a valid name: use letters, digits and _")
    return n


class Expr:
    """A value computed from one row. Combine with + - * == != < <= > >= & | ~."""

    __slots__ = ("_text",)
    __hash__ = None  # type: ignore[assignment]

    def __init__(self, text: str):
        self._text = text

    def __bool__(self):
        raise TypeError("a column has no single truth value; combine conditions with & | ~")

    def __repr__(self):
        return f"Expr({self._text})"

    def __add__(self, o): return _binary("+", self, o)
    def __radd__(self, o): return _binary("+", o, self)
    def __sub__(self, o): return _binary("-", self, o)
    def __rsub__(self, o): return _binary("-", o, self)
    def __mul__(self, o): return _binary("*", self, o)
    def __rmul__(self, o): return _binary("*", o, self)
    def __neg__(self): return _binary("-", 0, self)
    def __eq__(self, o): return _binary("=", self, o)  # type: ignore[override]
    def __ne__(self, o): return _binary("!=", self, o)  # type: ignore[override]
    def __lt__(self, o): return _binary("<", self, o)
    def __le__(self, o): return _binary("<=", self, o)
    def __gt__(self, o): return _binary(">", self, o)
    def __ge__(self, o): return _binary(">=", self, o)
    def __and__(self, o): return _binary("and", self, o)
    def __rand__(self, o): return _binary("and", o, self)
    def __or__(self, o): return _binary("or", self, o)
    def __ror__(self, o): return _binary("or", o, self)
    def __invert__(self): return Expr(f"(not {self._text})")


def col(name: str) -> Expr:
    """The value of a column."""
    return Expr(_name(name))


def lit(value: Union[int, str, bool]) -> Expr:
    """A constant."""
    if isinstance(value, bool):
        return Expr("true" if value else "false")
    if isinstance(value, int):
        return Expr(_int_text(value))
    if isinstance(value, str):
        return Expr('"' + value.replace("\\", "\\\\").replace('"', '\\"') + '"')
    raise TypeError(f"expected int, str or bool, not {type(value).__name__}")


def _expr(v) -> Expr:
    return v if isinstance(v, Expr) else lit(v)


def _column_or_expr(v) -> Expr:
    return col(v) if isinstance(v, str) else _expr(v)


def _binary(op: str, a, b) -> Expr:
    return Expr(f"({op} {_expr(a)._text} {_expr(b)._text})")


class Query:
    """An immutable description of a query. Call start() to run it."""

    __slots__ = ("_body", "_tables", "name")

    def __init__(self, body: str, tables: Dict[str, str], name: str = ""):
        self._body = body
        self._tables = tables
        self.name = name

    def _with(self, body: str, *others: "Query") -> "Query":
        tables = dict(self._tables)
        for q in others:
            if not isinstance(q, Query):
                raise TypeError(f"expected a query, not {type(q).__name__}")
            for n, d in q._tables.items():
                if tables.setdefault(n, d) != d:
                    raise ValueError(f"table '{n}' is declared twice with different columns")
        return Query(body, tables)

    @property
    def text(self) -> str:
        """The query as text, as accepted by every language binding."""
        return f"(query (tables {' '.join(self._tables.values())}) {self._body})"

    def where(self, condition: Expr) -> "Query":
        """Keep the rows satisfying a condition."""
        return self._with(f"(filter {self._body} {_expr(condition)._text})")

    def select(self, /, *columns: str, **computed) -> "Query":
        """Choose columns by name, and compute new ones: select("id", total=col("a") * 2)."""
        cols = [f"({_name(c)} {_name(c)})" for c in columns]
        cols += [f"({_name(n)} {_expr(e)._text})" for n, e in computed.items()]
        return self._with(f"(select {self._body} {' '.join(cols)})")

    def join(self, other: "Query", on: Union[str, Sequence[str], Mapping[str, str]]) -> "Query":
        """Pair rows with equal keys. `on` is a column, several, or {left: right}.
        The right side's key columns are dropped."""
        if isinstance(on, str):
            on = [on]
        pairs = on.items() if isinstance(on, Mapping) else [(c, c) for c in on]
        keys = " ".join(f"({_name(a)} {_name(b)})" for a, b in pairs)
        body = other._body if isinstance(other, Query) else ""
        return self._with(f"(join {self._body} {body} {keys})", other)

    def _pair(self, op: str, other: "Query") -> "Query":
        body = other._body if isinstance(other, Query) else ""
        return self._with(f"({op} {self._body} {body})", other)

    def union(self, other: "Query") -> "Query":
        """Rows of both, keeping duplicates (UNION ALL)."""
        return self._pair("union", other)

    def minus(self, other: "Query") -> "Query":
        """Subtract row counts. Counts can become negative."""
        return self._pair("minus", other)

    def distinct(self) -> "Query":
        """Each row present, once."""
        return self._with(f"(distinct {self._body})")

    def group_by(self, *keys: str) -> "Group":
        """Group by columns; with none, all rows form one group."""
        return Group(self, " ".join(_name(k) for k in keys))

    def reach(self, edges: "Query") -> "Query":
        """From (tag, node) rows, follow (from, to) edges any number of steps."""
        return self._pair("reach", edges)

    def closure(self) -> "Query":
        """All (a, b) joined by a path of one or more (from, to) edges."""
        return self._with(f"(closure {self._body})")

    def start(self, path: Union[None, str, bytes, "os.PathLike[Any]"] = None, *,
              sync: bool = True) -> "Live":
        """Check the query and start running it, with empty tables.

        With a path, the rows pushed are kept in that file, and starting again with it
        continues where the last run stopped. Any query over the same tables can use the
        file, one at a time.

        push then returns when its change is on the disk. With sync=False it is much
        faster, and a crash of the program still loses nothing, but a crash of the whole
        computer can lose the changes since the last call of sync()."""
        return Live(self.text, path, sync)


class Group:
    """Rows grouped by key. Groups without rows do not appear in results."""

    __slots__ = ("_q", "_keys")

    def __init__(self, q: Query, keys: str):
        self._q = q
        self._keys = keys

    def _agg(self, op: str, value: str, name: str) -> Query:
        return self._q._with(f"({op} {self._q._body} ({self._keys}){value} {_name(name)})")

    def count(self, name: str = "count") -> Query:
        return self._agg("count", "", name)

    def sum(self, value: Union[str, Expr], name: str = "sum") -> Query:
        return self._agg("sum", " " + _column_or_expr(value)._text, name)

    def min(self, value: Union[str, Expr], name: str = "min") -> Query:
        return self._agg("min", " " + _column_or_expr(value)._text, name)

    def max(self, value: Union[str, Expr], name: str = "max") -> Query:
        return self._agg("max", " " + _column_or_expr(value)._text, name)


def table(name: str, columns: Mapping[str, type] = {}, /, **more: type) -> Query:
    """Declare an input table: table("orders", id=int, city=str).
    Pass a dict for column names that are Python keywords, such as {"from": int}."""
    decl: List[Tuple[str, type]] = [*columns.items(), *more.items()]
    parts = []
    for c, t in decl:
        if t not in _TYPES:
            raise TypeError(f"column '{c}': use int, str or bool, not {t!r}")
        parts.append(f"({_name(c)} {_TYPES[t]})")
    return Query(f"(table {_name(name)})", {name: f"(table {name} {' '.join(parts)})"}, name)
