"""The checker must catch deliberately broken examples, and must not depend on the search."""

import ast
import random
import subprocess
import sys
import tempfile
import unittest
from itertools import combinations
from pathlib import Path

from capset.space import build_in_order, text, third_table
from checker.check import find_fault

ROOT = Path(__file__).resolve().parent.parent
GOOD = ["00", "01", "10", "11"]


def fault(pts: object, n: object = 2, size: object = None) -> str:
    if size is None and isinstance(pts, list):
        size = len(pts)
    return find_fault({"n": n, "size": size, "points": pts}) or "accepted"


class BrokenExamples(unittest.TestCase):
    def test_a_real_cap_set_is_accepted(self) -> None:
        self.assertEqual(fault(GOOD), "accepted")

    def test_hidden_line(self) -> None:
        self.assertIn("line found: 00 10 20", fault(["00", "10", "20", "11"]))

    def test_duplicate_point(self) -> None:
        self.assertIn("duplicate", fault([*GOOD, "00"]))

    def test_wrong_dimension(self) -> None:
        self.assertIn("wrong dimension", fault(["00", "01", "101"]))
        self.assertIn("wrong dimension", fault(GOOD, n=3))

    def test_false_size(self) -> None:
        self.assertIn("false size", fault(GOOD, size=5))

    def test_malformed_claims(self) -> None:
        for bad in (["03"], [[0, 0]], [0], "0011", None):
            with self.subTest(bad):
                self.assertNotEqual(fault(bad, size=1), "accepted")
        self.assertNotEqual(fault(GOOD, n=True), "accepted")
        self.assertNotEqual(find_fault([]), None)

    def test_one_planted_line_is_found_anywhere(self) -> None:
        rng = random.Random(5)
        for _ in range(40):
            n = rng.choice((3, 4))
            order = list(range(3**n))
            rng.shuffle(order)
            cap = build_in_order(n, order)
            a, b = rng.sample(cap, 2)
            broken = text(n, [*cap, third_table(n)[a][b]])
            rng.shuffle(broken)
            self.assertEqual(fault(text(n, cap), n=n), "accepted")
            self.assertIn("line found", fault(broken, n=n))


class Exhaustive(unittest.TestCase):
    def test_every_set_in_the_plane(self) -> None:
        """All 512 subsets of the 9 points, against a separately written list of the 12 lines."""
        pts = [f"{a}{b}" for a in range(3) for b in range(3)]
        lines = set()
        for a, b in ((i, j) for i in range(3) for j in range(3)):
            for da, db in ((0, 1), (1, 0), (1, 1), (1, 2)):
                lines.add(frozenset(f"{(a + k * da) % 3}{(b + k * db) % 3}" for k in range(3)))
        self.assertEqual(len(lines), 12)
        largest = 0
        for size in range(10):
            for subset in combinations(pts, size):
                clean = not any(line <= set(subset) for line in lines)
                self.assertEqual(fault(list(subset)) == "accepted", clean)
                largest = max(largest, size) if clean else largest
        self.assertEqual(largest, 4)


class Separate(unittest.TestCase):
    def test_checker_imports_only_the_standard_library(self) -> None:
        tree = ast.parse((ROOT / "checker" / "check.py").read_text(encoding="utf-8"))
        names = set()
        for node in ast.walk(tree):
            if isinstance(node, ast.Import):
                names |= {alias.name for alias in node.names}
            elif isinstance(node, ast.ImportFrom):
                self.assertEqual(node.level, 0)
                names.add(node.module or "")
        self.assertEqual(names, {"__future__", "json", "sys", "itertools"})

    def test_command_line(self) -> None:
        for body, code, word in (
            ('{"n": 1, "size": 2, "points": ["0", "1"]}', 0, "OK"),
            ('{"n": 1, "size": 3, "points": ["0", "1", "2"]}', 1, "REJECTED"),
            ("not json", 1, "REJECTED"),
        ):
            with self.subTest(body), tempfile.TemporaryDirectory() as folder:
                path = Path(folder) / "claim.json"
                path.write_text(body, encoding="utf-8")
                done = subprocess.run(
                    [sys.executable, "-m", "checker.check", str(path)],
                    cwd=ROOT, capture_output=True, text=True,
                )  # fmt: skip
                self.assertEqual(done.returncode, code)
                self.assertIn(word, done.stdout)


if __name__ == "__main__":
    unittest.main()
