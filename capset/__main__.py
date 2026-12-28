"""Command line. Run `python -m capset --help`."""

from __future__ import annotations

import argparse
import json
import random
import sys
from pathlib import Path

from . import KNOWN_BEST
from .experiment import METHODS, checker_judge, compare, summary
from .proposers import MutationProposer
from .prove import certify, lean_accepts, write_proofs
from .search import search


def find(args: argparse.Namespace) -> int:
    n: int = args.n
    known = KNOWN_BEST[n]
    out = Path(args.out)
    proof = out / f"cap_{n}.lean"

    def judge(dim: int, pts: list[str]) -> str | None:
        fault = checker_judge(dim, pts)
        if fault is None and args.prove and len(pts) >= known:
            fault = lean_accepts(dim, pts, proof)
        verdict = fault or "the checker could not break it"
        print(f"  {len(pts)} points: {verdict}")
        return fault

    rng = random.Random(args.seed)
    print(f"Searching dimension {n} with up to {args.budget} programs (known best: {known})")
    result = search(n, MutationProposer(rng), judge, args.budget, rng, goal=known)
    print(f"Best: {result.size} points after {result.builds} programs, scored by {result.program}")
    print("Points:", " ".join(result.points))
    if result.size < known:
        print(f"This falls short of the known best, {known}.")
    out.mkdir(parents=True, exist_ok=True)
    saved = out / f"cap_{n}.json"
    claim = {"n": n, "size": result.size, "points": result.points, "program": result.program}
    saved.write_text(json.dumps(claim, indent=1) + "\n", encoding="utf-8")
    print(f"Saved to {saved}")
    if args.prove and 0 < result.size < known:
        return int(lean_accepts(n, result.points, proof) is not None)
    return 0


def main() -> int:
    parser = argparse.ArgumentParser(prog="python -m capset")
    commands = parser.add_subparsers(required=True)

    p = commands.add_parser("find", help="search one dimension with evolved programs")
    p.add_argument("--n", type=int, choices=sorted(KNOWN_BEST), default=4)
    p.add_argument("--seed", type=int, default=1)
    p.add_argument("--budget", type=int, default=2000, help="programs to try")
    p.add_argument("--prove", action="store_true", help="also prove the result in Lean 4")
    p.add_argument("--out", default="out")
    p.set_defaults(run=find)

    p = commands.add_parser("compare", help="run every method and save the raw results")
    p.add_argument("--out", type=Path, required=True)
    p.add_argument("--n", type=int, nargs="+", default=sorted(KNOWN_BEST))
    p.add_argument("--budget", type=int, default=2000)
    p.add_argument("--seeds", type=int, default=10, help="use seeds 1 to this number")
    p.add_argument("--methods", nargs="+", choices=list(METHODS), default=list(METHODS))
    p.set_defaults(
        run=lambda a: compare(a.out, a.n, a.budget, list(range(1, a.seeds + 1)), a.methods)
    )

    p = commands.add_parser("summary", help="print the table for a saved comparison")
    p.add_argument("file", type=Path)
    p.set_defaults(run=lambda a: print(summary(a.file)))

    p = commands.add_parser("proofs", help="write the Lean proofs for a saved comparison")
    p.add_argument("file", type=Path)
    p.set_defaults(run=lambda a: print(*write_proofs(a.file), sep="\n"))

    p = commands.add_parser("certify", help="run Lean on every proof and broken example")
    p.add_argument("--out", type=Path, required=True)
    p.set_defaults(run=lambda a: 0 if certify(a.out) else 1)

    args = parser.parse_args()
    return int(args.run(args) or 0)


if __name__ == "__main__":
    sys.exit(main())
