"""Proposers write candidate programs. What they return is untrusted text."""

from __future__ import annotations

import random
from collections.abc import Sequence
from dataclasses import dataclass
from typing import Protocol

from .language import (
    ARITHMETIC,
    LOOP_NAMES,
    MAX_DEPTH,
    MAX_NODES,
    Expr,
    ProgramError,
    node_count,
    parse,
    show,
    validate,
)


@dataclass(frozen=True)
class Scored:
    """A program that has been run, with the size of the cap set it built."""

    program: str
    size: int


class Proposer(Protocol):
    def propose(self, parents: Sequence[Scored]) -> str:
        """Return the text of one new program, given a few good earlier ones."""


def random_program(rng: random.Random, depth: int = 4, in_sum: bool = False) -> Expr:
    if depth <= 1 or rng.random() < 0.2:
        leaves: list[Expr] = [
            rng.randint(-3, 3),
            ("x", rng.randint(0, 5)),
            ("count", rng.randint(0, 2)),
        ]
        if in_sum:
            leaves += [rng.choice(LOOP_NAMES)] * 4
        return rng.choice(leaves)
    if not in_sum and rng.random() < 0.25:
        return ("sum", random_program(rng, depth - 1, True))
    op = rng.choice(list(ARITHMETIC))
    return (op, *(random_program(rng, depth - 1, in_sum) for _ in range(ARITHMETIC[op])))


Path = tuple[int, ...]


def _places(expr: Expr, path: Path = (), in_sum: bool = False) -> list[tuple[Path, Expr, bool]]:
    """Every subexpression, with where it is and whether it sits inside a sum."""
    found = [(path, expr, in_sum)]
    if isinstance(expr, tuple) and expr[0] not in ("x", "count"):
        for i, arg in enumerate(expr[1:], start=1):
            found += _places(arg, (*path, i), in_sum or expr[0] == "sum")
    return found


def _replace(expr: Expr, path: Path, new: Expr) -> Expr:
    if not path:
        return new
    assert isinstance(expr, tuple)
    i = path[0]
    return (*expr[:i], _replace(expr[i], path[1:], new), *expr[i + 1 :])


class RandomProposer:
    """Writes programs from nothing, ignoring what worked before."""

    def __init__(self, rng: random.Random) -> None:
        self.rng = rng

    def propose(self, parents: Sequence[Scored]) -> str:
        return show(random_program(self.rng))


class MutationProposer:
    """Changes one good program, sometimes with a part of another. Runs offline."""

    def __init__(self, rng: random.Random) -> None:
        self.rng = rng

    def propose(self, parents: Sequence[Scored]) -> str:
        if not parents:
            return show(random_program(self.rng))
        for _ in range(20):
            child = self._change(parse(parents[0].program), parents)
            try:
                validate(child)
            except ProgramError:
                continue  # too large or too deep; try another change
            return show(child)
        return show(random_program(self.rng))

    def _change(self, expr: Expr, parents: Sequence[Scored]) -> Expr:
        rng = self.rng
        path, old, in_sum = rng.choice(_places(expr))
        roll = rng.random()
        if roll < 0.35:  # a fresh piece
            return _replace(expr, path, random_program(rng, rng.randint(1, 3), in_sum))
        if roll < 0.55:  # wrap the piece in an operation
            op = rng.choice([name for name, count in ARITHMETIC.items() if count == 2])
            other = random_program(rng, 2, in_sum)
            pair = (old, other) if rng.random() < 0.5 else (other, old)
            return _replace(expr, path, (op, *pair))
        if roll < 0.75:  # a piece of another parent
            donor = parse(rng.choice(parents).program)
            pieces = [piece for _, piece, inside in _places(donor) if inside == in_sum]
            return _replace(expr, path, rng.choice(pieces)) if pieces else expr
        if roll < 0.9:  # nudge a number
            if isinstance(old, int):
                return _replace(expr, path, old + rng.choice((-1, 1)))
            if isinstance(old, tuple) and old[0] in ("x", "count"):
                limit = 5 if old[0] == "x" else 2
                return _replace(expr, path, (old[0], rng.randint(0, limit)))
        # keep only one argument of an operation
        if isinstance(old, tuple) and old[0] in ARITHMETIC:
            return _replace(expr, path, rng.choice(old[1:]))
        return _replace(expr, path, random_program(rng, 2, in_sum))


LANGUAGE_NOTES = f"""You write scoring programs for a greedy builder of cap sets in F_3^n.
The builder visits all points from highest to lowest score (ties in counting order) and keeps each
point that does not complete a line with two points already kept. A larger final set is better.

A program is one expression that returns an integer:
  number                 a whole number from -99 to 99
  (x 2)                  coordinate 2 of the point (0, 1 or 2; the index wraps around)
  (count 0)              how many coordinates equal 0
  (add a b) (sub a b) (mul a b) (min a b) (max a b)
  (eq a b) (lt a b)      1 or 0
  (mod3 a)               remainder after division by 3
  (if a b c)             b when a > 0, otherwise c
  (sum e)                adds e over all coordinates, treated as a ring; inside it, `here` is the
                         coordinate, `next` the one after it, `pos` its position. No nested sums.
At most {MAX_NODES} parts and {MAX_DEPTH} levels deep.
Reply with one program that differs from the examples, and nothing else."""


class ClaudeProposer:
    """Asks a language model for the next program.

    NOT RUN: this class has never been used against the real API, and no result in this repo comes
    from it. It costs money to run. Its tests use a stand-in client, which shows the text handling
    works and nothing about the service or how good its programs would be.
    """

    def __init__(self, model: str = "claude-opus-5-6", client: object | None = None) -> None:
        if client is None:
            import anthropic

            client = anthropic.Anthropic()
        self.client = client
        self.model = model

    def propose(self, parents: Sequence[Scored]) -> str:
        examples = "\n".join(f"size {p.size}: {p.program}" for p in parents) or "(none yet)"
        response = self.client.beta.messages.create(  # type: ignore[attr-defined]
            model=self.model,
            max_tokens=16000,
            output_config={"effort": "medium"},
            betas=["server-side-fallback-2026-07-01"],
            fallbacks="default",
            system=LANGUAGE_NOTES,
            messages=[{"role": "user", "content": f"Earlier programs:\n{examples}"}],
        )
        if response.stop_reason != "end_turn":
            return ""  # not a program, so the parser rejects it and the search moves on
        return "".join(b.text for b in response.content if b.type == "text").strip()


__all__ = [
    "ClaudeProposer",
    "MutationProposer",
    "Proposer",
    "RandomProposer",
    "Scored",
    "node_count",
    "random_program",
]
