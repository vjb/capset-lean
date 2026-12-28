"""The search loop: propose a program, build its set, let a judge try to break it."""

from __future__ import annotations

import random
from collections.abc import Callable
from dataclasses import dataclass, field

from .language import Point, ProgramError, compile_program, node_count, parse
from .proposers import Proposer, Scored
from .space import build_by_score, text

# A judge gets the dimension and the points, and returns why it rejects them, or None to accept.
Judge = Callable[[int, list[str]], "str | None"]
Builder = Callable[[int, Callable[[Point], int]], list[int]]

ISLANDS = 4
ISLAND_SIZE = 25
RESTART_EVERY = 500


@dataclass
class Outcome:
    n: int
    size: int = 0
    points: list[str] = field(default_factory=list)
    program: str | None = None
    builds: int = 0
    builds_to_best: int = 0
    bad_programs: int = 0
    rejected: list[str] = field(default_factory=list)


@dataclass
class Member:
    scored: Scored
    nodes: int


def _rank(member: Member) -> tuple[int, int]:
    return (member.scored.size, -member.nodes)  # larger set first, then shorter program


def _restart(islands: list[list[Member]], rng: random.Random) -> None:
    """Refill the weaker half of the islands, each from the best program of a stronger one."""
    islands.sort(key=lambda isle: max(map(_rank, isle), default=(0, 0)), reverse=True)
    half = len(islands) // 2
    for i in range(half, len(islands)):
        donor = rng.choice(islands[:half])
        islands[i] = [max(donor, key=_rank)] if donor else []


def search(
    n: int,
    proposer: Proposer,
    judge: Judge,
    budget: int,
    rng: random.Random,
    goal: int | None = None,
    builder: Builder = build_by_score,
) -> Outcome:
    """Spend `budget` proposals, or stop early once an accepted set reaches `goal`.

    Any set that would become the new best goes to the judge first. A rejected one is recorded and
    dropped, and the loop goes back to proposing.
    """
    out = Outcome(n)
    islands: list[list[Member]] = [[] for _ in range(ISLANDS)]
    for step in range(1, budget + 1):
        island = islands[step % ISLANDS]
        parents = [
            max(rng.sample(island, min(3, len(island))), key=_rank).scored
            for _ in range(2)
            if island
        ]
        program = proposer.propose(parents)
        out.builds = step
        try:
            expr = parse(program)
        except ProgramError:
            out.bad_programs += 1
            continue
        chosen = builder(n, compile_program(expr))
        if len(chosen) > out.size:
            candidate = text(n, chosen)
            reason = judge(n, candidate)
            if reason is not None:
                out.rejected.append(reason)
                continue
            out.size, out.points, out.program = len(chosen), candidate, program
            out.builds_to_best = step
            if goal is not None and out.size >= goal:
                break
        if all(program != m.scored.program for m in island):
            island.append(Member(Scored(program, len(chosen)), node_count(expr)))
            if len(island) > ISLAND_SIZE:
                island.remove(min(island, key=_rank))
        if step % RESTART_EVERY == 0:
            _restart(islands, rng)
    return out
