"""The small language candidate programs are written in.

A program is one expression that gives a point a score, for example

    (add (mul 3 (count 0)) (sum (eq here next)))

Candidates are untrusted text. They are parsed into a tree and interpreted here; nothing is ever
passed to Python's eval or exec. There are no loops, names, imports or calls to the outside, so a
program can only return an integer. Size, depth and number limits bound the work it can cause.
"""

from __future__ import annotations

import re
from collections.abc import Callable
from typing import Union

Expr = Union[int, str, tuple["Expr", ...]]
Point = tuple[int, ...]

MAX_TEXT = 2000
MAX_NODES = 60
MAX_DEPTH = 12
MAX_CONSTANT = 99
CLAMP = 10**9

# Operator name -> number of arguments.
ARITHMETIC = {
    "add": 2, "sub": 2, "mul": 2, "min": 2, "max": 2, "eq": 2, "lt": 2, "mod3": 1, "if": 3,
}  # fmt: skip
# Only meaningful inside (sum ...), which visits every coordinate, treating them as a ring.
LOOP_NAMES = ("here", "next", "pos")


class ProgramError(ValueError):
    """The text is not a valid program."""


def parse(text: str) -> Expr:
    """Turn untrusted text into a checked expression tree, or raise ProgramError."""
    if len(text) > MAX_TEXT:
        raise ProgramError("program text is too long")
    tokens = re.findall(r"[()]|[^\s()]+", text)
    expr, used = _read(tokens, 0, 1)
    if used != len(tokens):
        raise ProgramError("unexpected text after the program")
    validate(expr)
    return expr


def _read(tokens: list[str], at: int, depth: int) -> tuple[Expr, int]:
    if at >= len(tokens):
        raise ProgramError("program ends early")
    token = tokens[at]
    if token == ")":
        raise ProgramError("unexpected )")
    if token != "(":
        return (int(token) if re.fullmatch(r"-?[0-9]{1,3}", token) else token), at + 1
    if depth > MAX_DEPTH:
        raise ProgramError("program is nested too deeply")
    items: list[Expr] = []
    at += 1
    while at < len(tokens) and tokens[at] != ")":
        item, at = _read(tokens, at, depth + 1)
        items.append(item)
    if at >= len(tokens):
        raise ProgramError("missing )")
    return tuple(items), at + 1


def validate(expr: Expr) -> None:
    """Raise ProgramError unless the tree uses only the language and stays inside its limits."""
    if node_count(expr) > MAX_NODES:
        raise ProgramError("program is too large")
    _validate(expr, 1, False)


def _validate(expr: Expr, depth: int, in_sum: bool) -> None:
    if depth > MAX_DEPTH:
        raise ProgramError("program is nested too deeply")
    if isinstance(expr, int):
        if abs(expr) > MAX_CONSTANT:
            raise ProgramError("constant is out of range")
        return
    if isinstance(expr, str):
        if expr not in LOOP_NAMES:
            raise ProgramError(f"unknown name {expr!r}")
        if not in_sum:
            raise ProgramError(f"{expr!r} is only allowed inside sum")
        return
    if not expr or not isinstance(expr[0], str):
        raise ProgramError("an operator name must come first")
    op, args = expr[0], expr[1:]
    if op in ("x", "count"):
        if len(args) != 1 or not isinstance(args[0], int) or args[0] < 0:
            raise ProgramError(f"{op} takes one non-negative number")
        return
    if op == "sum":
        if in_sum:
            raise ProgramError("sum cannot be nested")
        if len(args) != 1:
            raise ProgramError("sum takes one argument")
        _validate(args[0], depth + 1, True)
        return
    if op not in ARITHMETIC:
        raise ProgramError(f"unknown operator {op!r}")
    if len(args) != ARITHMETIC[op]:
        raise ProgramError(f"{op} takes {ARITHMETIC[op]} argument(s)")
    for arg in args:
        _validate(arg, depth + 1, in_sum)


def node_count(expr: Expr) -> int:
    if isinstance(expr, tuple):
        return 1 + sum(node_count(arg) for arg in expr[1:])
    return 1


def show(expr: Expr) -> str:
    if isinstance(expr, tuple):
        return "(" + " ".join(show(part) for part in expr) + ")"
    return str(expr)


Evaluator = Callable[[Point, int], int]


def compile_program(expr: Expr) -> Callable[[Point], int]:
    """Build a function that interprets the expression for one point."""
    validate(expr)
    run = _compile(expr)
    return lambda point: run(point, 0)


def _clamp(value: int) -> int:
    return max(-CLAMP, min(CLAMP, value))


def _compile(expr: Expr) -> Evaluator:
    if isinstance(expr, int):
        constant = expr
        return lambda p, i: constant
    if isinstance(expr, str):
        if expr == "here":
            return lambda p, i: p[i]
        if expr == "next":
            return lambda p, i: p[(i + 1) % len(p)]
        return lambda p, i: i
    op = expr[0]
    if op == "x" or op == "count":
        number = expr[1]
        assert isinstance(number, int)
        if op == "x":
            return lambda p, i: p[number % len(p)]
        return lambda p, i: p.count(number)
    if op == "sum":
        body = _compile(expr[1])
        return lambda p, i: _clamp(sum(body(p, j) for j in range(len(p))))
    if op == "mod3":
        inner = _compile(expr[1])
        return lambda p, i: inner(p, i) % 3
    a, b = _compile(expr[1]), _compile(expr[2])
    if op == "if":
        c = _compile(expr[3])
        return lambda p, i: b(p, i) if a(p, i) > 0 else c(p, i)
    if op == "add":
        return lambda p, i: _clamp(a(p, i) + b(p, i))
    if op == "sub":
        return lambda p, i: _clamp(a(p, i) - b(p, i))
    if op == "mul":
        return lambda p, i: _clamp(a(p, i) * b(p, i))
    if op == "min":
        return lambda p, i: min(a(p, i), b(p, i))
    if op == "max":
        return lambda p, i: max(a(p, i), b(p, i))
    if op == "eq":
        return lambda p, i: int(a(p, i) == b(p, i))
    assert op == "lt"
    return lambda p, i: int(a(p, i) < b(p, i))
