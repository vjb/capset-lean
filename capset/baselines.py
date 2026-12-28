"""Simple searches to compare with. Each uses the same number of builds as the program search."""

from __future__ import annotations

import random
from collections.abc import Callable

from .search import Judge, Outcome
from .space import build_in_order, build_least_blocking, text


def _repeat(n: int, budget: int, judge: Judge, build: Callable[[], list[int]]) -> Outcome:
    out = Outcome(n)
    for step in range(1, budget + 1):
        chosen = build()
        out.builds = step
        if len(chosen) > out.size:
            candidate = text(n, chosen)
            reason = judge(n, candidate)
            if reason is not None:
                out.rejected.append(reason)
                continue
            out.size, out.points, out.builds_to_best = len(chosen), candidate, step
    return out


def random_order(n: int, budget: int, judge: Judge, rng: random.Random) -> Outcome:
    """Visit the points in a fresh random order each time."""

    def build() -> list[int]:
        order = list(range(3**n))
        rng.shuffle(order)
        return build_in_order(n, order)

    return _repeat(n, budget, judge, build)


def greedy(n: int, budget: int, judge: Judge, rng: random.Random) -> Outcome:
    """Always take the point that blocks the fewest others, with fresh random tie-breaks."""
    return _repeat(n, budget, judge, lambda: build_least_blocking(n, rng))
