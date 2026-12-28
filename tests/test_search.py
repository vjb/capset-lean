"""The builders, the loop, and what happens when a judge says no."""

import json
import random
import unittest
from collections.abc import Callable, Sequence
from pathlib import Path
from types import SimpleNamespace
from typing import Any

from capset import baselines
from capset.experiment import checker_judge, summary
from capset.language import Point, compile_program, parse
from capset.proposers import ClaudeProposer, MutationProposer, RandomProposer, Scored
from capset.search import search
from capset.space import build_by_score, build_least_blocking, points, text, third_table
from checker.check import find_fault

ROOT = Path(__file__).resolve().parent.parent


class Builders(unittest.TestCase):
    def test_third_point_completes_the_line(self) -> None:
        for n in (1, 2, 3):
            pts, table = points(n), third_table(n)
            for a in range(3**n):
                for b in range(3**n):
                    total = zip(pts[a], pts[b], pts[table[a][b]], strict=True)
                    self.assertTrue(all(sum(t) % 3 == 0 for t in total))

    def test_least_blocking_matches_a_slow_version(self) -> None:
        """The fast version keeps running counts; recount from nothing at every step."""
        table = third_table(3)
        for seed in range(10):
            chosen = build_least_blocking(3, random.Random(seed))
            taken: list[int] = []
            free = set(range(27))
            for pick in chosen:
                cost = {p: len({table[p][q] for q in taken} & free) for p in free}
                self.assertEqual(cost[pick], min(cost.values()))
                free -= {table[pick][q] for q in taken} | {pick}
                taken.append(pick)
            self.assertFalse(free)


class Loop(unittest.TestCase):
    def test_same_seed_same_result(self) -> None:
        def once() -> object:
            rng = random.Random(3)
            return search(4, MutationProposer(rng), checker_judge, 200, rng)

        self.assertEqual(once(), once())

    def test_every_method_spends_the_whole_budget(self) -> None:
        for run in (baselines.random_order, baselines.greedy):
            self.assertEqual(run(3, 50, checker_judge, random.Random(1)).builds, 50)
        rng = random.Random(1)
        self.assertEqual(search(3, RandomProposer(rng), checker_judge, 50, rng).builds, 50)

    def test_a_broken_builder_is_caught_and_the_search_goes_on(self) -> None:
        """A faulty builder that sometimes adds a line: no such set may come out."""
        calls = 0

        def faulty(n: int, score: Callable[[Point], int]) -> list[int]:
            nonlocal calls
            calls += 1
            good = build_by_score(n, score)
            return [*good, third_table(n)[good[0]][good[1]]] if calls % 2 else good

        rng = random.Random(1)
        out = search(3, MutationProposer(rng), checker_judge, 200, rng, builder=faulty)
        self.assertTrue(out.rejected)
        self.assertTrue(all("line found" in reason for reason in out.rejected))
        self.assertGreater(out.size, 0)
        self.assertIsNone(find_fault({"n": 3, "size": out.size, "points": out.points}))

    def test_bad_programs_are_counted_and_skipped(self) -> None:
        class Hostile:
            def propose(self, parents: Sequence[Scored]) -> str:
                return "__import__('os')"

        out = search(2, Hostile(), checker_judge, 10, random.Random(1))
        self.assertEqual((out.size, out.bad_programs), (0, 10))


class ClaudeProposerWithStandInClient(unittest.TestCase):
    """No model is called here. This covers our text handling only."""

    def proposer(self, stop: str, answer: str) -> tuple[ClaudeProposer, list[dict[str, Any]]]:
        sent: list[dict[str, Any]] = []

        def create(**request: Any) -> object:
            sent.append(request)
            blocks = [SimpleNamespace(type="thinking"), SimpleNamespace(type="text", text=answer)]
            return SimpleNamespace(stop_reason=stop, content=blocks)

        messages = SimpleNamespace(create=create)
        return ClaudeProposer(client=SimpleNamespace(beta=SimpleNamespace(messages=messages))), sent

    def test_sends_parents_and_returns_text(self) -> None:
        proposer, sent = self.proposer("end_turn", "(count 0)\n")
        self.assertEqual(proposer.propose([Scored("(x 1)", 9)]), "(count 0)")
        self.assertIn("size 9: (x 1)", sent[0]["messages"][0]["content"])

    def test_a_refusal_is_not_a_program(self) -> None:
        proposer, _ = self.proposer("refusal", "sorry")
        self.assertEqual(proposer.propose([]), "")

    def test_the_search_accepts_it_as_a_proposer(self) -> None:
        proposer, _ = self.proposer("end_turn", "(count 0)")
        out = search(3, proposer, checker_judge, 3, random.Random(1))
        self.assertEqual(out.program, "(count 0)")


class SavedResults(unittest.TestCase):
    def test_saved_sets_pass_the_checker_and_rebuild_from_their_programs(self) -> None:
        files = sorted((ROOT / "results").glob("compare-*.jsonl"))
        self.assertTrue(files)
        for path in files:
            for line in path.read_text(encoding="utf-8").splitlines()[1:]:
                run = json.loads(line)
                self.assertIsNone(find_fault(run))
                if run["program"]:
                    built = build_by_score(run["n"], compile_program(parse(run["program"])))
                    self.assertEqual(text(run["n"], built), run["points"])

    def test_readme_table_is_the_saved_result(self) -> None:
        table = summary(ROOT / "results" / "compare-2000.jsonl")
        self.assertIn(table, (ROOT / "README.md").read_text(encoding="utf-8"))


if __name__ == "__main__":
    unittest.main()
