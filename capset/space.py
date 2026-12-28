"""Points of F_3^n and the greedy builders that turn an order or a score into a cap set.

A point is stored as an index: its coordinates read as a base-3 number, first coordinate most
significant. Three distinct points are on a line exactly when they add up to zero in every
coordinate, so any two points decide the third.
"""

from __future__ import annotations

import random
from collections.abc import Callable, Iterable
from functools import lru_cache
from itertools import product

from .language import Point


@lru_cache(maxsize=None)
def points(n: int) -> tuple[Point, ...]:
    return tuple(product(range(3), repeat=n))


@lru_cache(maxsize=None)
def third_table(n: int) -> tuple[tuple[int, ...], ...]:
    """table[a][b] is the index of the point that completes a line with a and b."""
    if n == 0:
        return ((0,),)
    smaller = third_table(n - 1)
    size = 3 ** (n - 1)
    return tuple(
        tuple(
            ((-(a // size) - high) % 3) * size + low
            for high in range(3)
            for low in smaller[a % size]
        )
        for a in range(3**n)
    )


def text(n: int, indexes: Iterable[int]) -> list[str]:
    """Readable form: one string of digits per point, sorted."""
    return ["".join(map(str, points(n)[i])) for i in sorted(indexes)]


def build_in_order(n: int, order: Iterable[int]) -> list[int]:
    """Take points in the given order, skipping any that would complete a line."""
    table = third_table(n)
    blocked = bytearray(3**n)
    chosen: list[int] = []
    for p in order:
        if blocked[p]:
            continue
        row = table[p]
        for q in chosen:
            blocked[row[q]] = 1
        blocked[p] = 1
        chosen.append(p)
    return chosen


def build_by_score(n: int, score: Callable[[Point], int]) -> list[int]:
    """Highest score first; equal scores keep the plain counting order."""
    scores = [score(p) for p in points(n)]
    return build_in_order(n, sorted(range(3**n), key=lambda i: -scores[i]))


def build_least_blocking(n: int, rng: random.Random) -> list[int]:
    """Always take a free point that blocks the fewest free points, breaking ties at random.

    cost[p] is kept equal to the number of free points that taking p would newly block.
    """
    table = third_table(n)
    total = 3**n
    free = set(range(total))
    cost = [0] * total
    chosen: list[int] = []
    while free:
        least = min(cost[p] for p in free)
        pick = rng.choice([p for p in sorted(free) if cost[p] == least])
        row = table[pick]
        gone = {row[q] for q in chosen} & free
        gone.add(pick)
        free -= gone
        # Points that are no longer free stop counting against the pairs that would block them.
        for q in gone:
            for s in chosen:
                cost[table[q][s]] -= 1
        chosen.append(pick)
        # The new member can now form lines with every remaining free point.
        for q in free:
            cost[row[q]] += 1
    return chosen
