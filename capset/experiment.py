"""Compare the program search with simpler ones, on equal numbers of builds, and save every run."""

from __future__ import annotations

import json
import random
import statistics
import time
from collections import defaultdict
from collections.abc import Callable
from dataclasses import asdict
from pathlib import Path

from checker.check import find_fault

from . import KNOWN_BEST, baselines
from .proposers import MutationProposer, RandomProposer
from .record import provenance
from .search import Judge, Outcome, search


def checker_judge(n: int, pts: list[str]) -> str | None:
    return find_fault({"n": n, "size": len(pts), "points": pts})


METHODS: dict[str, Callable[[int, int, Judge, random.Random], Outcome]] = {
    "random order": baselines.random_order,
    "greedy": baselines.greedy,
    "random programs": lambda n, budget, judge, rng: search(
        n, RandomProposer(rng), judge, budget, rng
    ),
    "evolved programs": lambda n, budget, judge, rng: search(
        n, MutationProposer(rng), judge, budget, rng
    ),
}


def compare(
    out: Path, dimensions: list[int], budget: int, seeds: list[int], methods: list[str]
) -> None:
    """Save one JSON line per run. The file must be new, so no result is ever overwritten."""
    out.parent.mkdir(parents=True, exist_ok=True)
    with out.open("x", encoding="utf-8", newline="\n") as f:

        def write(record: dict[str, object]) -> None:
            f.write(json.dumps(record) + "\n")
            f.flush()

        write(provenance())
        for n in dimensions:
            for method in methods:
                for seed in seeds:
                    start = time.perf_counter()
                    outcome = METHODS[method](n, budget, checker_judge, random.Random(seed))
                    seconds = round(time.perf_counter() - start, 2)
                    write({
                        "method": method, "seed": seed, "budget": budget,
                        "seconds": seconds, **asdict(outcome),
                    })  # fmt: skip
                    print(f"n={n} {method} seed={seed}: {outcome.size} ({seconds}s)", flush=True)


def summary(path: Path) -> str:
    """The table in the README, worked out from a saved file."""
    runs: dict[tuple[int, str], list[int]] = defaultdict(list)
    methods: list[str] = []
    for line in path.read_text(encoding="utf-8").splitlines()[1:]:
        run = json.loads(line)
        runs[run["n"], run["method"]].append(run["size"])
        if run["method"] not in methods:
            methods.append(run["method"])
    rows = [
        "| Dimension | Known best | " + " | ".join(m.capitalize() for m in methods) + " |",
        "|---" * (len(methods) + 2) + "|",
    ]
    for n in sorted({n for n, _ in runs}):
        cells = [
            f"{max(runs[n, m])} ({statistics.median(runs[n, m]):g})" if (n, m) in runs else "-"
            for m in methods
        ]
        rows.append(f"| {n} | {KNOWN_BEST[n]} | " + " | ".join(cells) + " |")
    return "\n".join(rows)
