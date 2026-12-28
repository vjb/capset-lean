"""A published cap set of the largest possible size in dimension 6, for comparison.

This one was NOT found by the search. It is the set A1 from Lemma 2.14 of Fred Tyrrell, "New lower
bounds for cap sets", Discrete Analysis 2023:20 (arXiv:2209.10045), which credits Calderbank and
Fishburn (1994) and Edel (2004). It joins two families of points:

- the points with exactly three non-zero coordinates, in one of ten positions listed in the paper;
- the points with no zeros and an even number of 1s.
"""

from __future__ import annotations

from .space import points

SOURCE = "Tyrrell 2023, arXiv:2209.10045, Lemma 2.14, set A1"
POSITIONS = ("123", "124", "135", "146", "156", "236", "245", "256", "345", "346")


def cap_112() -> list[str]:
    chosen = []
    for p in points(6):
        nonzero = "".join(str(i) for i, x in enumerate(p, start=1) if x)
        if nonzero in POSITIONS or (len(nonzero) == 6 and p.count(1) % 2 == 0):
            chosen.append("".join(map(str, p)))
    return chosen
