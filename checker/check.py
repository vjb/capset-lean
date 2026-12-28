"""Independent check of a claimed cap set. Shares no code with the search.

It goes straight from the definition: look at every group of three different points and see whether
they add up to zero in every coordinate. That is slower than the search's lookup table, on purpose,
so that a mistake there cannot also hide here.

    python -m checker.check result.json

The file holds {"n": 4, "size": 20, "points": ["0000", "0001", ...]}; other keys are ignored.
"""

from __future__ import annotations

import json
import sys
from itertools import combinations


def find_fault(claim: object) -> str | None:
    """Return the first thing wrong with the claim, or None if it holds."""
    if not isinstance(claim, dict):
        return "the claim is not an object"
    n, size, pts = claim.get("n"), claim.get("size"), claim.get("points")
    if type(n) is not int or n < 1:
        return "n must be a whole number of at least 1"
    if type(size) is not int:
        return "size must be a whole number"
    if not isinstance(pts, list):
        return "points must be a list"
    vectors: list[tuple[int, ...]] = []
    for p in pts:
        if not isinstance(p, str) or any(c not in "012" for c in p):
            return f"{p!r} is not a string of the digits 0, 1 and 2"
        if len(p) != n:
            return f"wrong dimension: {p} has {len(p)} coordinates, not {n}"
        vectors.append(tuple(int(c) for c in p))
    if len(set(vectors)) != len(vectors):
        return "duplicate point"
    if len(vectors) != size:
        return f"false size: claims {size} points but lists {len(vectors)}"
    for a, b, c in combinations(range(len(vectors)), 3):
        columns = zip(vectors[a], vectors[b], vectors[c], strict=True)
        if all((x + y + z) % 3 == 0 for x, y, z in columns):
            return f"line found: {pts[a]} {pts[b]} {pts[c]}"
    return None


def main(argv: list[str]) -> int:
    if len(argv) != 1:
        print("usage: python -m checker.check result.json", file=sys.stderr)
        return 2
    try:
        with open(argv[0], encoding="utf-8") as f:
            claim = json.load(f)
    except (OSError, ValueError) as error:
        print(f"REJECTED: cannot read the file: {error}")
        return 1
    fault = find_fault(claim)
    if fault:
        print(f"REJECTED: {fault}")
        return 1
    print(f"OK: {claim['size']} points in dimension {claim['n']}, no three on a line")
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
